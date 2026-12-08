import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")


@app.cell
def _():
    import itertools
    import time
    from collections import deque

    import marimo as mo
    import z3

    return deque, itertools, mo, time, z3


@app.cell
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1: Exclusão mútua num anel com testemunho

    $N$ processos em anel, um único testemunho. Cada processo $i$ tem $w_i$ (à espera), $c_i$ (na secção crítica)
    e $t_i$ (tem o testemunho). Em cada transição move-se um só processo, por uma das regras:

    | regra | condição | efeito (o resto fica igual) |
    |---|---|---|
    | pedir | $\neg w_i\land\neg c_i$ | $w_i'=\mathtt{T}$ |
    | entrar | $w_i\land t_i$ | $w_i'=\mathtt{F},\ c_i'=\mathtt{T}$ |
    | sair | $c_i$ | $c_i'=\mathtt{F},\ t_i'=\mathtt{F},\ t_{i+1}'=\mathtt{T}$ |
    | passar | $\neg w_i\land\neg c_i\land t_i$ | $t_i'=\mathtt{F},\ t_{i+1}'=\mathtt{T}$ |
    | regenerar (variante) | $w_i\land\neg t_i$ | $t_i'=\mathtt{T}$ |

    $\mathsf I\equiv\bigwedge_i(\neg w_i\land\neg c_i)\land t_0\land\bigwedge_{i\ne0}\neg t_i$ e
    $\mathsf E\equiv\bigvee_{i<j}c_i\land c_j$. Usa-se $N\ge2$ (com $N=1$ as duas escritas de $t$ em *sair* e
    *passar* entrariam em conflito).

    **A pergunta.** O sistema garante exclusão mútua, isto é, é impossível dois processos estarem ao mesmo tempo na
    secção crítica? Em termos do SFOTS $\langle\mathsf X,\mathsf I,\mathsf T,\mathsf E\rangle$: $\mathsf E$ é
    inalcançável a partir de $\mathsf I$, para qualquer $N$?

    **A ideia-chave.** A segurança assenta num invariante simples: *existe um único testemunho, e quem está na secção
    crítica tem o testemunho*,
    $$\mathrm{Inv}\equiv\Big(\sum_it_i=1\Big)\land\bigwedge_i(c_i\to t_i).$$
    É verdadeiro no estado inicial, preserva-se em todas as regras e exclui o erro (dois $c$ acesos exigiriam dois $t$
    acesos). A propriedade $\neg\mathsf E$ sozinha **não** é indutiva, e é por isso que a $k$-indução simples falha
    (§3) e que PDR, interpolantes e Spacer têm de descobrir um invariante por si (§4, §5). Com a regra *regenerar* o
    invariante deixa de ser preservado e o sistema fica inseguro (§2, §6–7).

    **Notação dos estados.** `p0:W-T` quer dizer: processo 0 à espera (`W`), fora da secção crítica (`-`) e com
    testemunho (`T`). Um processo na secção crítica aparece como `p1:-CT`.

    | Secção | O que se faz |
    |---|---|
    | 1 | Construir o SFOTS em Z3 para qualquer $N$, e validá-lo contra uma BFS independente |
    | 2 | BMC: sem erro até $K$ passos; com regeneração, traço de erro mínimo |
    | 3 | $k$-indução: a propriedade $\neg\mathsf E$ não é indutiva sozinha |
    | 4–5 | PDR de `pdr_lia.py` e interpolantes e invariantes, via CHCs |
    | 6–7 | Spacer direto, variante com regeneração e comparação para $N$ crescente |
    | 8 | Bónus: invariante escrito à mão e $k$-indução reforçada |
    | 9 | Análise dos resultados e conclusões |
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 1. O SFOTS

    Cada regra aplicada ao processo $i$ é uma fórmula $\mathsf T_{r,i}(\mathsf X,\mathsf X')$ = condição ∧ efeitos ∧
    *frame* ($v'=v$ para toda a variável que a regra não escreve). $\mathsf T$ é a disjunção de todas, por isso
    só uma regra num só processo se aplica por passo. O *frame* é gerado por uma única função.
    `anel(N, regenera)` devolve um objeto com $\mathsf X$, $\mathsf X'$, $\mathsf I$, $\mathsf T$, $\mathsf E$ e as
    versões `I_em`, `T_em`, `E_em`, `estado(k)` para instanciar em outras cópias das variáveis.
    """)
    return


@app.cell
def _(z3):
    class SFOTS:
        """Σ = ⟨X, I, T, E⟩ do anel com N processos. Variáveis por processo: w, c, t."""

        def __init__(self, N, regenera=False):
            self.N, self.regenera = N, regenera
            self.nomes = [f"{variavel}{i}" for i in range(N) for variavel in "wct"]
            self.X = [z3.Bool(nome) for nome in self.nomes]
            self.Xp = [z3.Bool(nome + "'") for nome in self.nomes]
            self.nomes_regras = ["pedir", "entrar", "sair", "passar"] + (["regenerar"] if regenera else [])
            self.regras = [(regra, i, self.regra_em(regra, i, self.X, self.Xp))
                           for regra in self.nomes_regras for i in range(N)]
            self.I, self.E = self.I_em(self.X), self.E_em(self.X)
            self.T = self.T_em(self.X, self.Xp)

        def indice(self, processo, variavel):
            return 3 * (processo % self.N) + "wct".index(variavel)

        def estado(self, k):
            """Cópia X_k das variáveis de estado."""
            return [z3.Bool(f"{nome}@{k}") for nome in self.nomes]

        def I_em(self, X):
            inativos = [z3.Not(X[self.indice(i, v)]) for i in range(self.N) for v in "wc"]
            testemunhos = [X[self.indice(0, "t")]] + [z3.Not(X[self.indice(i, "t")]) for i in range(1, self.N)]
            return z3.And(inativos + testemunhos)

        def E_em(self, X):
            return z3.Or([z3.And(X[self.indice(i, "c")], X[self.indice(j, "c")])
                          for i in range(self.N) for j in range(i + 1, self.N)])

        def regra_em(self, regra, i, X, Xp):
            espera, critica, testemunho = (self.indice(i, v) for v in "wct")
            testemunho_seguinte = self.indice(i + 1, "t")
            inativo = z3.And(z3.Not(X[espera]), z3.Not(X[critica]))
            if regra == "pedir":
                condicao, efeitos, escritas = inativo, [Xp[espera]], {espera}
            elif regra == "entrar":
                condicao = z3.And(X[espera], X[testemunho])
                efeitos, escritas = [z3.Not(Xp[espera]), Xp[critica]], {espera, critica}
            elif regra == "sair":
                condicao = X[critica]
                efeitos = [z3.Not(Xp[critica]), z3.Not(Xp[testemunho]), Xp[testemunho_seguinte]]
                escritas = {critica, testemunho, testemunho_seguinte}
            elif regra == "passar":
                condicao = z3.And(inativo, X[testemunho])
                efeitos = [z3.Not(Xp[testemunho]), Xp[testemunho_seguinte]]
                escritas = {testemunho, testemunho_seguinte}
            else:
                condicao, efeitos, escritas = z3.And(X[espera], z3.Not(X[testemunho])), [Xp[testemunho]], {testemunho}
            frame = [Xp[k] == X[k] for k in range(len(X)) if k not in escritas]
            return z3.And(condicao, *efeitos, *frame)

        def T_em(self, X, Xp):
            return z3.Or([self.regra_em(regra, i, X, Xp) for regra in self.nomes_regras for i in range(self.N)])

    def anel(N, regenera=False):
        """SFOTS do anel com N processos (N >= 2), com ou sem a regra regenerar."""
        assert N >= 2
        return SFOTS(N, regenera)

    return SFOTS, anel


@app.cell
def _(z3):
    def avalia(sistema, formula, *estados):
        """Valor de f(X) ou f(X, X') em estados concretos (tuplos de bool)."""
        substituicoes = [(x, z3.BoolVal(v)) for x, v in zip(sistema.X, estados[0])]
        if len(estados) > 1:
            substituicoes += [(x, z3.BoolVal(v)) for x, v in zip(sistema.Xp, estados[1])]
        return z3.is_true(z3.simplify(z3.substitute(formula, *substituicoes)))

    def mostra_estado(sistema, estado):
        """p0:W-T = processo 0 à espera (W), fora da secção crítica (-), com testemunho (T)."""
        return "  ".join(f"p{i}:" + ("W" if estado[3 * i] else "-") + ("C" if estado[3 * i + 1] else "-")
                         + ("T" if estado[3 * i + 2] else "-") for i in range(sistema.N))

    def regras_do_passo(sistema, antes, depois):
        """Regra(s) e processo que explicam a transição antes → depois."""
        return [f"{regra}({i})" for regra, i, formula in sistema.regras if avalia(sistema, formula, antes, depois)]

    def eh_traco(sistema, traco):
        """Começa em I, cada passo satisfaz T e acaba em E."""
        return (avalia(sistema, sistema.I, traco[0]) and avalia(sistema, sistema.E, traco[-1])
                and all(avalia(sistema, sistema.T, a, b) for a, b in zip(traco, traco[1:])))

    def tabela_traco(sistema, traco):
        linhas = [f"| 0 | (inicial) | `{mostra_estado(sistema, traco[0])}` |"]
        for passo, (antes, depois) in enumerate(zip(traco, traco[1:]), 1):
            regra = ", ".join(regras_do_passo(sistema, antes, depois))
            linhas.append(f"| {passo} | {regra} | `{mostra_estado(sistema, depois)}` |")
        return "| passo | regra(processo) | estado |\n|---|---|---|\n" + "\n".join(linhas)

    return avalia, eh_traco, mostra_estado, regras_do_passo, tabela_traco


@app.cell
def _(anel, mo):
    exemplo = anel(2)
    exemplo_regenera = anel(2, True)
    mo.md(f"""
    Para $N=2$: $\\mathsf X=${exemplo.X} ($3N={3 * exemplo.N}$ booleanos),

    `I = {exemplo.I}`

    `E = {exemplo.E}`

    $\\mathsf T$ tem {len(exemplo.regras)} regras (4 × $N$), e {len(exemplo_regenera.regras)} com `regenera=True`.
    Por exemplo, `sair(1)` = `{exemplo.regra_em("sair", 1, exemplo.X, exemplo.Xp)}`
    (o sucessor de 1 é 0, e $w_0,w_1,c_0$ ficam iguais).
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Referência independente: BFS

    As regras são escritas de novo em Python, sem Z3, com uma pesquisa em largura a partir do estado inicial.
    Serve para validar $\mathsf T$ estado a estado e como oráculo de segurança, profundidade do erro e
    estados acessíveis para todos os algoritmos.
    """)
    return


@app.cell
def _(deque):
    def altera(estado, mudancas):
        novo = list(estado)
        for posicao, valor in mudancas.items():
            novo[posicao] = valor
        return tuple(novo)

    def sucessores_concretos(N, estado, regenera):
        """Lista de (regra, processo, estado seguinte), em Python puro."""
        resultado = []
        for i in range(N):
            espera, critica, testemunho = 3 * i, 3 * i + 1, 3 * i + 2
            testemunho_seguinte = 3 * ((i + 1) % N) + 2
            inativo = not estado[espera] and not estado[critica]
            if inativo:
                resultado.append(("pedir", i, altera(estado, {espera: True})))
            if estado[espera] and estado[testemunho]:
                resultado.append(("entrar", i, altera(estado, {espera: False, critica: True})))
            if estado[critica]:
                resultado.append(("sair", i, altera(estado, {critica: False, testemunho: False,
                                                             testemunho_seguinte: True})))
            if inativo and estado[testemunho]:
                resultado.append(("passar", i, altera(estado, {testemunho: False, testemunho_seguinte: True})))
            if regenera and estado[espera] and not estado[testemunho]:
                resultado.append(("regenerar", i, altera(estado, {testemunho: True})))
        return resultado

    def estado_inicial(N):
        return tuple(v for i in range(N) for v in (False, False, i == 0))

    def bfs(N, regenera):
        """Devolve ({estado acessível: profundidade}, profundidade mínima de um erro ou None)."""
        inicial = estado_inicial(N)
        visitados, fila, profundidade_erro = {inicial: 0}, deque([inicial]), None
        while fila:
            atual = fila.popleft()
            if sum(atual[3 * i + 1] for i in range(N)) >= 2 and profundidade_erro is None:
                profundidade_erro = visitados[atual]
            for _, _, seguinte in sucessores_concretos(N, atual, regenera):
                if seguinte not in visitados:
                    visitados[seguinte] = visitados[atual] + 1
                    fila.append(seguinte)
        return visitados, profundidade_erro

    return bfs, estado_inicial, sucessores_concretos


@app.cell
def _(anel, avalia, bfs, estado_inicial, itertools, mo, sucessores_concretos, z3):
    linhas_validacao = []
    for N_teste in (2, 3):
        for regenera_teste in (False, True):
            sistema_teste = anel(N_teste, regenera_teste)
            tudo_igual = True
            for estado_teste in itertools.product([False, True], repeat=3 * N_teste):
                esperados = {seg for _, _, seg in sucessores_concretos(N_teste, estado_teste, regenera_teste)}
                T_neste_estado = z3.substitute(sistema_teste.T, *[(x, z3.BoolVal(v))
                                                                  for x, v in zip(sistema_teste.X, estado_teste)])
                fora_dos_esperados = z3.Not(z3.Or([z3.And([x == v for x, v in zip(sistema_teste.Xp, seg)])
                                                   for seg in esperados] or [z3.BoolVal(False)]))
                solver_teste = z3.Solver()
                solver_teste.add(T_neste_estado, fora_dos_esperados)
                tudo_igual = tudo_igual and solver_teste.check() == z3.unsat
                tudo_igual = tudo_igual and all(avalia(sistema_teste, sistema_teste.T, estado_teste, seg)
                                                for seg in esperados)
                tudo_igual = tudo_igual and avalia(sistema_teste, sistema_teste.I, estado_teste) == (
                    estado_teste == estado_inicial(N_teste))
                tudo_igual = tudo_igual and avalia(sistema_teste, sistema_teste.E, estado_teste) == (
                    sum(estado_teste[3 * i + 1] for i in range(N_teste)) >= 2)
            assert tudo_igual
            acessiveis_teste, profundidade_teste = bfs(N_teste, regenera_teste)
            linhas_validacao.append(
                f"| {N_teste} | {'com' if regenera_teste else 'sem'} regeneração | {2 ** (3 * N_teste)} | "
                f"{len(acessiveis_teste)} | {'inacessível' if profundidade_teste is None else profundidade_teste} | ✅ |")
    acessiveis_n3 = len(bfs(3, False)[0])
    mo.md("""
    Em todos os $2^{3N}$ estados, $\\mathsf T$, $\\mathsf I$ e $\\mathsf E$ do Z3 coincidem com as regras em Python:

    | $N$ | variante | estados possíveis | acessíveis (BFS) | profundidade mínima do erro | coincide |
    |---|---|---|---|---|---|
    """ + "\n    ".join(linhas_validacao) + """

    """ + f"""
    Os estados acessíveis são uma pequena parte dos possíveis (ex.: {acessiveis_n3} em {2 ** 9} para $N=3$), o que
    explica o comportamento da $k$-indução.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 2. BMC

    `bmc(sistema, K)` resolve, para $k=0,1,\dots,K$ e de forma incremental,
    $\mathsf I(\mathsf X_0)\land\bigwedge_{j<k}\mathsf T(\mathsf X_j,\mathsf X_{j+1})\land\mathsf E(\mathsf X_k)$
    e devolve o traço mais curto, ou `None`. `None` não prova segurança: só exclui erros em $\le K$ passos.
    """)
    return


@app.cell
def _(z3):
    def bmc(sistema, K):
        """Traço mais curto (≤ K transições) de I a E, como lista de estados concretos, ou None."""
        estados = [sistema.estado(0)]
        solver = z3.Solver()
        solver.add(sistema.I_em(estados[0]))
        for k in range(K + 1):
            if k > 0:
                estados.append(sistema.estado(k))
                solver.add(sistema.T_em(estados[k - 1], estados[k]))
            solver.push()
            solver.add(sistema.E_em(estados[k]))
            if solver.check() == z3.sat:
                modelo = solver.model()
                return [tuple(bool(z3.is_true(modelo.eval(x, model_completion=True))) for x in estado)
                        for estado in estados[:k + 1]]
            solver.pop()
        return None

    return (bmc,)


@app.cell
def _(anel, bfs, bmc, eh_traco, estado_inicial, mo, sucessores_concretos, tabela_traco):
    K_BMC = 10
    linhas_bmc = []
    passos_bmc = {False: set(), True: set()}
    for N_bmc in range(2, 7):
        for regenera_bmc in (False, True):
            sistema_bmc = anel(N_bmc, regenera_bmc)
            traco_bmc = bmc(sistema_bmc, K_BMC)
            _, profundidade_bfs = bfs(N_bmc, regenera_bmc)
            if traco_bmc is None:
                assert profundidade_bfs is None
            else:
                assert len(traco_bmc) - 1 == profundidade_bfs and eh_traco(sistema_bmc, traco_bmc)
                passos_bmc[regenera_bmc].add(len(traco_bmc) - 1)
            linhas_bmc.append(f"| {N_bmc} | {'com' if regenera_bmc else 'sem'} | "
                              f"{'—' if traco_bmc is None else len(traco_bmc) - 1} | "
                              f"{'—' if profundidade_bfs is None else profundidade_bfs} | ✅ |")

    def traco_geral(N):
        """pedir(1), regenerar(1), entrar(1), pedir(0), entrar(0): só envolve os processos 0 e 1."""
        estado = estado_inicial(N)
        traco = [estado]
        for regra, processo in (("pedir", 1), ("regenerar", 1), ("entrar", 1), ("pedir", 0), ("entrar", 0)):
            estado = next(seguinte for r, i, seguinte in sucessores_concretos(N, estado, True)
                          if (r, i) == (regra, processo))
            traco.append(estado)
        return traco

    N_gerais = range(2, 9)
    for N_geral in N_gerais:
        assert eh_traco(anel(N_geral, True), traco_geral(N_geral))
        assert bfs(N_geral, True)[1] == 5
    sistema_regenera = anel(3, True)
    traco_regenera = bmc(sistema_regenera, K_BMC)
    mo.md("""
    | $N$ | regeneração | passos do traço (BMC, $K=10$) | profundidade mínima (BFS) | traço válido e igual à BFS |
    |---|---|---|---|---|
    """ + "\n    ".join(linhas_bmc) + f"""

    Sem regeneração o BMC não encontra erro até $K={K_BMC}$ em nenhum dos $N$ da tabela (isto não prova
    segurança, só exclui erros em $\\le {K_BMC}$ passos). Com regeneração o traço mais curto tem
    {sorted(passos_bmc[True])} passos em todos eles. Isto vale para **qualquer** $N\\ge2$ porque o traço só envolve os
    processos 0 e 1: o processo 1 pede, regenera um segundo testemunho e entra; o processo 0 pede e entra com o
    testemunho original. Esse traço foi construído para $N={min(N_gerais)},\\dots,{max(N_gerais)}$ e validado com
    `eh_traco`, e a BFS confirma que 5 é o mínimo nesses mesmos $N$. Para $N=3$ (`W` espera, `C` secção crítica,
    `T` testemunho):

    """ + tabela_traco(sistema_regenera, traco_regenera).replace("\n", "\n    ") + """

    Dois processos ficam na secção crítica ao mesmo tempo.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 3. $k$-indução

    Com $P\equiv\neg\mathsf E$:

    - **base:** $\mathsf I(\mathsf X_0)\land\bigwedge\mathsf T\land\bigvee_{j<k}\neg P(\mathsf X_j)$ é `unsat`;
    - **passo:** $\bigwedge_{j<k}P(\mathsf X_j)\land\bigwedge_{j<k}\mathsf T(\mathsf X_j,\mathsf X_{j+1})\land\neg P(\mathsf X_k)$
      é `unsat`, com $\mathsf X_0$ arbitrário (não inicial).

    Se o passo é `sat`, o modelo é um contra-exemplo ao passo indutivo ($k+1$ estados). Só seria um contra-exemplo
    real se $\mathsf X_0$ fosse acessível.
    """)
    return


@app.cell
def _(z3):
    def k_inducao(sistema, k, propriedade=None, simples=False):
        """Devolve dict(base, passo, contra_exemplo); 'unsat' = prova, 'sat' = falha.

        simples=True exige que os k+1 estados do passo indutivo sejam distintos dois a dois."""
        if propriedade is None:
            propriedade = lambda X: z3.Not(sistema.E_em(X))
        estados_base = [sistema.estado(f"base{i}") for i in range(k)]
        solver_base = z3.Solver()
        solver_base.add(sistema.I_em(estados_base[0]))
        for i in range(1, k):
            solver_base.add(sistema.T_em(estados_base[i - 1], estados_base[i]))
        solver_base.add(z3.Or([z3.Not(propriedade(estado)) for estado in estados_base]))

        estados_passo = [sistema.estado(f"passo{i}") for i in range(k + 1)]
        solver_passo = z3.Solver()
        for i in range(k):
            solver_passo.add(propriedade(estados_passo[i]), sistema.T_em(estados_passo[i], estados_passo[i + 1]))
        solver_passo.add(z3.Not(propriedade(estados_passo[k])))
        if simples:
            for i in range(k + 1):
                for j in range(i + 1, k + 1):
                    solver_passo.add(z3.Or([x != y for x, y in zip(estados_passo[i], estados_passo[j])]))

        resultado_passo, contra_exemplo = solver_passo.check(), None
        if resultado_passo == z3.sat:
            modelo = solver_passo.model()
            contra_exemplo = [tuple(bool(z3.is_true(modelo.eval(x, model_completion=True))) for x in estado)
                              for estado in estados_passo]
        return {"base": str(solver_base.check()), "passo": str(resultado_passo), "contra_exemplo": contra_exemplo}

    return (k_inducao,)


@app.cell
def _(anel, bfs, k_inducao, mo, mostra_estado, regras_do_passo):
    linhas_kind, passo_fecha = [], {}
    for N_kind in (2, 3, 4):
        resultados_kind = [k_inducao(anel(N_kind), k) for k in range(1, 7)]
        assert all(r["base"] == "unsat" for r in resultados_kind)
        passo_fecha[N_kind] = [k for k, r in enumerate(resultados_kind, 1) if r["passo"] == "unsat"]
        assert passo_fecha[N_kind] == list(range(min(passo_fecha[N_kind], default=7), 7))
        linhas_kind.append(f"| {N_kind} | " + " | ".join(
            f"base {'✅' if r['base'] == 'unsat' else '❌'} / passo {'✅' if r['passo'] == 'unsat' else '❌'}"
            for r in resultados_kind) + " |")

    sistema_kind = anel(2)
    contra_exemplo_kind = k_inducao(sistema_kind, 2)["contra_exemplo"]
    acessiveis_kind, _ = bfs(2, False)
    assert all(estado not in acessiveis_kind for estado in contra_exemplo_kind)
    assert all(sum(estado[3 * i + 2] for i in range(2)) == 1 for estado in acessiveis_kind)
    n_testemunhos_x0 = sum(contra_exemplo_kind[0][3 * i + 2] for i in range(2))
    texto_passo = "O passo indutivo " + "; ".join(
        f"com $N={N_f}$ " + (f"fecha a partir de $k={min(ks)}$ (e falha antes)" if ks and min(ks) > 1
                              else "fecha logo com $k=1$" if ks else "falha em todos os $k\\le6$ testados")
        for N_f, ks in passo_fecha.items()) + "."
    linhas_contra_exemplo = [
        f"| X_{j} | `{mostra_estado(sistema_kind, estado)}` | {sum(estado[3 * i + 2] for i in range(2))} | "
        f"{'—' if j == 0 else ', '.join(regras_do_passo(sistema_kind, contra_exemplo_kind[j - 1], estado))} |"
        for j, estado in enumerate(contra_exemplo_kind)]
    mo.md("""
    | $N$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ |
    |---|---|---|---|---|---|---|
    """ + "\n    ".join(linhas_kind) + """

    O caso base passa sempre (o sistema é seguro). """ + texto_passo + """

    **Contra-exemplo ao passo indutivo ($N=2$, $k=2$):**

    | estado | valores | nº de testemunhos | regra |
    |---|---|---|---|
    """ + "\n    ".join(linhas_contra_exemplo) + f"""

    $\\mathsf X_0$ tem {n_testemunhos_x0} testemunho(s) e não está entre os {len(acessiveis_kind)} estados acessíveis
    da BFS: as regras só movem o testemunho (*sair*, *passar*) e nunca criam outro, logo $\\sum_it_i=1$ em todo o
    estado acessível (verificado na BFS). $\\neg\\mathsf E$ não fala de testemunhos e por isso não é $k$-indutiva com $k$ pequeno. Falta um
    invariante mais forte (§5 e §8).
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### 3.1 $k$-indução com estados distintos

    A definição do Capítulo 4 exige que os $k+1$ estados do passo indutivo sejam **distintos dois a dois**,
    $\bigwedge_{i<j}\mathsf X_i\neq\mathsf X_j$. Sem isso a $k$-indução nunca fecharia num sistema com ciclos na região
    dos estados que satisfazem $P$. `k_inducao(sistema, k, simples=True)` acrescenta essa condição ao passo. A tabela
    mostra se o passo indutivo fecha (✅) ou falha (❌), com e sem a restrição.
    """)
    return


@app.cell
def _(anel, bfs, k_inducao, mo):
    VALORES_K_DISTINTOS = range(1, 11)
    linhas_distintos, primeiro_fecho = [], {}
    for N_dist in (2, 3):
        sistema_dist = anel(N_dist)
        for simples_dist in (False, True):
            resultados_dist = [k_inducao(sistema_dist, k_dist, simples=simples_dist) for k_dist in VALORES_K_DISTINTOS]
            assert all(r["base"] == "unsat" for r in resultados_dist)
            fecha_dist = [k_dist for k_dist, r in zip(VALORES_K_DISTINTOS, resultados_dist) if r["passo"] == "unsat"]
            primeiro_fecho[(N_dist, simples_dist)] = min(fecha_dist, default=None)
            linhas_distintos.append(
                f"| {N_dist} | {'distintos' if simples_dist else 'sem restrição'} | "
                + " | ".join("✅" if r["passo"] == "unsat" else "❌" for r in resultados_dist) + " |")
    coincidem_distintos = all(primeiro_fecho[(N_dist, False)] == primeiro_fecho[(N_dist, True)] for N_dist in (2, 3))
    texto_fecho = "; ".join(
        f"$N={N_dist}$: "
        + (f"fecha a partir de $k={primeiro_fecho[(N_dist, True)]}$" if primeiro_fecho[(N_dist, True)]
           else f"não fecha até $k={max(VALORES_K_DISTINTOS)}$")
        for N_dist in (2, 3))
    mo.md("""
    | $N$ | estados | """ + " | ".join(f"$k={k_dist}$" for k_dist in VALORES_K_DISTINTOS) + """ |
    |---|---|""" + "---|" * len(VALORES_K_DISTINTOS) + """
    """ + "\n    ".join(linhas_distintos) + f"""

    Com estados distintos: {texto_fecho}. """ + (
        "Neste sistema a restrição não muda o resultado dos $k$ testados: nesses $k$ o passo indutivo não depende de "
        "ciclos na região dos estados inacessíveis. Mantém-se por ser a definição rigorosa da $k$-indução. "
        if coincidem_distintos else
        "A restrição altera o resultado em pelo menos um caso, por isso é necessária para a definição rigorosa. ") + f"""
    O passo indutivo parte de **qualquer** estado que satisfaz $P$ e não só dos acessíveis (para $N=3$ são
    {len(bfs(3, False)[0])} acessíveis em $2^9={2 ** 9}$), e por isso só fecha quando $k$ é maior do que os caminhos
    de estados sem erro (acessíveis ou não) que terminam em $\\mathsf E$.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 4. PDR (`pdr_lia.py`)

    Usa-se o `PDR` de `pdr_lia.py` sem o alterar. O PDR só aceita variáveis inteiras e CFAs, por isso cada
    booleano $b$ passa a um inteiro $x_b\in\{0,1\}$ (a ocorrência de $b$ vira $x_b=1$) e o CFA tem um local de
    trabalho:

    | ramo | $\tau$ |
    |---|---|
    | `system → do` | $\mathrm{dom}(\mathsf X')\land\mathsf I(\mathsf X')$ |
    | `do → do` | $\mathrm{dom}(\mathsf X)\land\mathrm{dom}(\mathsf X')\land\mathsf T(\mathsf X,\mathsf X')$ |
    | `do → error` | $\mathrm{dom}(\mathsf X)\land\mathrm{dom}(\mathsf X')\land\mathsf E(\mathsf X)\land\mathsf X'=\mathsf X$ |

    com $\mathrm{dom}(\mathsf V)\equiv\bigwedge_{v\in\mathsf V}0\le v\le1$, em todos os ramos que escrevem em
    $\mathsf X'$ (e em $\mathsf X$, o que é correto porque os estados acessíveis respeitam o domínio e evita
    predecessores fora de $\{0,1\}$). A tradução é uma bijeção entre estados booleanos e estados inteiros no
    domínio. O invariante inteiro volta a booleano com `para_booleano`: cada comparação sobre
    variáveis em $\{0,1\}$ (por exemplo $1\le x_{c_0}$) é substituída pela fórmula booleana equivalente (aqui $c_0$),
    e o resultado é verificado por `e_invariante` (§5). Por isso os lemas aparecem sem `If`.
    O PDR corre com um limite de tempo de relógio (`limite_s`): sem alterar `pdr_lia.py`, embrulha-se o método
    `tem_predecessor` desta instância para levantar o `Limite` do próprio PDR quando o prazo acaba.
    """)
    return


@app.cell
def _():
    import pdr_lia 
    _, definicoes_pdr = pdr_lia.app.run()
    PDR, CFA_PDR = definicoes_pdr["PDR"], definicoes_pdr["CFA"]
    Limite_PDR = definicoes_pdr["Limite"]
    return CFA_PDR, Limite_PDR, PDR


@app.cell
def _(CFA_PDR, Limite_PDR, PDR, itertools, time, z3):
    def traduz_para_cfa(sistema):
        """SFOTS booleano → CFA de pdr_lia (inteiros 0/1; locais system, do, error)."""
        inteiros = [z3.Int(nome) for nome in sistema.nomes]
        inteiros_seguintes = [z3.Int(nome + "'") for nome in sistema.nomes]
        substituicoes = [(b, x == 1) for b, x in zip(sistema.X, inteiros)]
        substituicoes += [(b, x == 1) for b, x in zip(sistema.Xp, inteiros_seguintes)]
        para_inteiros = lambda formula: z3.substitute(formula, *substituicoes)
        dominio = lambda variaveis: z3.And([z3.And(v >= 0, v <= 1) for v in variaveis])
        inicial_seguinte = para_inteiros(z3.substitute(sistema.I, *zip(sistema.X, sistema.Xp)))
        ramos = {
            ("system", "do"): z3.And(dominio(inteiros_seguintes), inicial_seguinte),
            ("do", "do"): z3.And(dominio(inteiros), dominio(inteiros_seguintes), para_inteiros(sistema.T)),
            ("do", "error"): z3.And(dominio(inteiros), dominio(inteiros_seguintes), para_inteiros(sistema.E),
                                    *[xp == x for x, xp in zip(inteiros, inteiros_seguintes)]),
        }
        return CFA_PDR(sistema.nomes, ramos, "anel"), inteiros

    def para_booleano(formula, inteiros, booleanos):
        """Volta dos inteiros 0/1 do PDR para booleanos, sem `If` nem comparações com 0 e 1.

        Cada comparação aritmética sobre variáveis em {0,1} equivale a uma fórmula booleana sobre os booleanos
        correspondentes (tabela de verdade sobre as suas poucas variáveis). Por exemplo `1 <= x_c0` passa a `c0`.
        Os conectivos lógicos mantêm-se. O resultado é equivalente à fórmula inteira em todo o estado do domínio.
        """
        booleano_de = {str(x): b for x, b in zip(inteiros, booleanos)}
        cache = {}

        def variaveis_do_atomo(expressao):
            encontradas, pendentes = {}, [expressao]
            while pendentes:
                atual = pendentes.pop()
                if z3.is_const(atual) and atual.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    encontradas[str(atual)] = atual
                else:
                    pendentes.extend(atual.children())
            return [encontradas[nome] for nome in sorted(encontradas)]

        def converte(expressao):
            if expressao in cache:
                return cache[expressao]
            conectivos = (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_NOT, z3.Z3_OP_IMPLIES)
            if z3.is_true(expressao) or z3.is_false(expressao):
                resultado = expressao
            elif z3.is_app(expressao) and expressao.decl().kind() in conectivos:
                resultado = expressao.decl()(*[converte(filho) for filho in expressao.children()])
            else:
                variaveis = variaveis_do_atomo(expressao)
                booleanos_do_atomo = [booleano_de[str(v)] for v in variaveis]
                casos = []
                for valores in itertools.product((0, 1), repeat=len(variaveis)):
                    valor = z3.simplify(z3.substitute(expressao, *[(v, z3.IntVal(x)) for v, x in zip(variaveis, valores)]))
                    if z3.is_true(valor):
                        casos.append(z3.And([b if x else z3.Not(b) for b, x in zip(booleanos_do_atomo, valores)]
                                            or [z3.BoolVal(True)]))
                resultado = z3.Or(casos) if casos else z3.BoolVal(False)
            cache[expressao] = resultado
            return resultado

        return z3.simplify(converte(formula))

    def executa_pdr(sistema, max_obrigacoes=200_000, limite_s=None):
        """Corre o PDR. Devolve dict(res, frames, obrigacoes, invariante booleano, caminho).

        `limite_s` corta o PDR por tempo de relógio sem alterar `pdr_lia.py`: nesta instância embrulha-se o método
        que consulta o Z3 (`tem_predecessor`) para levantar o `Limite` do próprio PDR quando o prazo acaba.
        Nesse caso `res` é "excedeu o limite"."""
        cfa, inteiros = traduz_para_cfa(sistema)
        pdr = PDR(cfa, max_N=30, max_passos=max_obrigacoes)
        prazo_esgotado = []
        if limite_s is not None:
            fim = time.time() + limite_s
            consulta_original = pdr.tem_predecessor

            def consulta_com_prazo(*argumentos, **nomeados):
                if time.time() > fim:
                    prazo_esgotado.append(True)
                    raise Limite_PDR
                return consulta_original(*argumentos, **nomeados)

            pdr.tem_predecessor = consulta_com_prazo
        resultado, testemunho = pdr.resolve()
        invariante = None
        if resultado == "sat":
            invariante = para_booleano(testemunho["do"], inteiros, sistema.X)
        res = "excedeu o limite" if prazo_esgotado else {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[resultado]
        return {"res": res, "frames": pdr.N, "obrigacoes": pdr.passos, "invariante": invariante,
                "caminho": testemunho if resultado == "unsat" else None}

    return (executa_pdr, para_booleano, traduz_para_cfa)


@app.cell
def _(mo):
    mo.md(r"""
    ## 5. Interpolantes e invariantes

    Algoritmo da 1ª parte do Capítulo 4, com $R_n$ (acessíveis em $n$ passos, sobre $\mathsf X_0..\mathsf X_n$) e
    $U_m$ (estados que chegam a $\mathsf E$ em $m$ passos, sobre $\mathsf Y_m..\mathsf Y_0$):

    1. $n=m=0$, $R_0\equiv\mathsf I(\mathsf X_0)$, $U_0\equiv\mathsf E(\mathsf Y_0)$.
    2. Se $Q_{n,m}\equiv R_n\land(\mathsf X_n=\mathsf Y_m)\land U_m$ é `sat`: **unsafe** com o par $(n,m)$.
    3. $C\leftarrow$ interpolante de $(A\equiv R_n\land\mathsf X_n=\mathsf Y_m,\ B\equiv U_m)$.
    4. Se $C(\mathsf X_n)\land\mathsf T(\mathsf X_n,\mathsf X_{n+1})\land\neg C(\mathsf X_{n+1})$ é `unsat`: $C$ é invariante, **safe**.
    5. **Majorante:** $S\leftarrow C$. Enquanto $S(\mathsf X_n)\land\mathsf T(\mathsf X_n,\mathsf Y_m)\land U_m$ for `unsat`:
       $C^*\leftarrow$ interpolante desse par; se $C^*\to S$, $S$ é invariante (**safe**); senão $S\leftarrow S\lor C^*$
       (até `max_maj` vezes).
    6. Incrementa-se $n$ ($R_{n+1}\equiv R_n\land\mathsf T(\mathsf X_n,\mathsf X_{n+1})$) ou $m$
       ($U_{m+1}\equiv U_m\land\mathsf T(\mathsf Y_{m+1},\mathsf Y_m)$), alternadamente, e volta-se a 2.

    **`interpolante(A, B)`** usa CHCs: $C$ é um predicado sobre as variáveis comuns com as cláusulas $A\to C$ e
    $C\land B\to\bot$, resolvidas pelo Spacer. O modelo pode ter quantificadores, que se eliminam com `qe`
    (exato, porque as variáveis são booleanas). Se o Spacer responde `unknown` ao reutilizar interpolantes na
    rotina do majorante, essa tentativa é abandonada.

    **`e_invariante(sistema, invariante)`** verifica só com `Solver` (sem PDR nem interpolantes) que
    $\mathsf I\land\neg\mathrm{inv}$, $\mathrm{inv}\land\mathsf T\land\neg\mathrm{inv}'$ e $\mathrm{inv}\land\mathsf E$
    são `unsat`.
    """)
    return


@app.cell
def _(z3):
    def e_invariante(sistema, invariante):
        """Testes de insatisfazibilidade: inicial, indução e segurança. Devolve dict nome → bool."""
        invariante_seguinte = z3.substitute(invariante, *zip(sistema.X, sistema.Xp))
        testes = {"I ∧ ¬inv": z3.And(sistema.I, z3.Not(invariante)),
                  "inv ∧ T ∧ ¬inv'": z3.And(invariante, sistema.T, z3.Not(invariante_seguinte)),
                  "inv ∧ E": z3.And(invariante, sistema.E)}
        resultados = {}
        for nome, formula in testes.items():
            solver = z3.Solver()
            solver.add(formula)
            resultados[nome] = solver.check() == z3.unsat
        return resultados

    return (e_invariante,)


@app.cell
def _(z3):
    class SpacerFalhou(Exception):
        """O Spacer ou o solver não deram uma resposta definitiva."""

    def variaveis_livres(formula):
        encontradas, visitados = set(), set()

        def percorre(expressao):
            if expressao in visitados:
                return
            visitados.add(expressao)
            if z3.is_app(expressao):
                if expressao.num_args() == 0 and expressao.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    encontradas.add(expressao)
                for filho in expressao.children():
                    percorre(filho)
            elif z3.is_quantifier(expressao):
                percorre(expressao.body())
        percorre(formula)
        return encontradas

    def tem_quantificador(formula):
        return z3.is_quantifier(formula) or (z3.is_app(formula) and any(tem_quantificador(f) for f in formula.children()))

    def elimina_quantificadores(formula, timeout=10_000):
        """Elimina quantificadores com qe e simplifica (timeout em ms; o Z3 levanta exceção se o excede)."""
        if not tem_quantificador(formula):
            return z3.simplify(formula)
        objetivo = z3.Goal()
        objetivo.add(formula)
        tatica = z3.TryFor(z3.Then("qe", "ctx-solver-simplify"), timeout)
        return z3.simplify(z3.Or([z3.And(*sub) for sub in tatica(objetivo)]))

    def interpolante(A, B, timeout=20_000):
        """Interpolante de (A, B) calculado com CHCs no Spacer, sobre as variáveis comuns."""
        livres_A, livres_B = variaveis_livres(A), variaveis_livres(B)
        comuns = sorted(livres_A & livres_B, key=str)
        predicado = z3.Function("Itp", *[v.sort() for v in comuns], z3.BoolSort())
        solver = z3.SolverFor("HORN")
        solver.set("timeout", timeout)
        solver.add(z3.ForAll(list(livres_A), z3.Implies(A, predicado(*comuns))),
                   z3.ForAll(list(livres_B), z3.Implies(z3.And(predicado(*comuns), B), z3.BoolVal(False))))
        if solver.check() != z3.sat:
            raise SpacerFalhou("Spacer sem modelo")
        try:
            return elimina_quantificadores(solver.model().eval(predicado(*comuns)), timeout=min(timeout, 10_000))
        except z3.Z3Exception as erro:    # a tática qe excedeu o tempo: o Z3 levanta exceção em vez de dar unknown
            raise SpacerFalhou(f"eliminação de quantificadores falhou ({erro})")

    def insatisfazivel(*formulas, timeout=20_000):
        solver = z3.Solver()
        solver.set("timeout", timeout)
        solver.add(*formulas)
        resultado = solver.check()
        if resultado == z3.unknown:
            raise SpacerFalhou("solver: unknown")
        return resultado == z3.unsat

    return SpacerFalhou, elimina_quantificadores, insatisfazivel, interpolante


@app.cell
def _(SpacerFalhou, insatisfazivel, interpolante, time, z3):
    class _Prazo(Exception):
        """O limite de tempo do itp_mc acabou."""

    def nos_ast(formula):
        """Número de nós distintos da AST de uma fórmula Z3."""
        nos, pendentes = set(), [formula]
        while pendentes:
            expressao = pendentes.pop()
            if expressao not in nos:
                nos.add(expressao)
                pendentes.extend(expressao.children())
        return len(nos)

    def itp_mc(sistema, max_iteracoes=20, max_majorante=8, registo=None, limite_s=None):
        """Devolve (resultado, invariante ou None, (n, m), iterações).

        resultado: safe, unsafe, unknown (o Spacer/solver não respondeu) ou "excedeu o limite" (esgotou `limite_s`)."""
        X = lambda i: sistema.estado(f"X{i}")
        Y = lambda j: sistema.estado(f"Y{j}")
        em = lambda formula, estado: z3.substitute(formula, *zip(sistema.X, estado))
        para_base = lambda formula, estado: z3.substitute(formula, *zip(estado, sistema.X))
        iguais = lambda a, b: z3.And([x == y for x, y in zip(a, b)])
        anota = registo.append if registo is not None else (lambda texto: None)
        fim = None if limite_s is None else time.time() + limite_s

        def restante():
            """Milissegundos para a próxima chamada ao solver (no máximo 20 s); levanta _Prazo se o prazo acabou."""
            if fim is None:
                return 20_000
            ms = int((fim - time.time()) * 1000)
            if ms <= 0:
                raise _Prazo
            return min(20_000, ms)

        prazo_esgotado = lambda: fim is not None and time.time() >= fim - 0.25
        ins = lambda *formulas: insatisfazivel(*formulas, timeout=restante())
        itp = lambda A, B: interpolante(A, B, timeout=restante())

        n = m = 0
        alcancavel, co_alcancavel = sistema.I_em(X(0)), sistema.E_em(Y(0))
        iteracao = 0
        try:
            for iteracao in range(1, max_iteracoes + 1):
                juncao = z3.And(alcancavel, iguais(X(n), Y(m)))
                if not ins(juncao, co_alcancavel):
                    anota(f"({n},{m}): Q é sat, unsafe")
                    return "unsafe", None, (n, m), iteracao
                candidato = para_base(itp(juncao, co_alcancavel), Y(m))
                anota(f"({n},{m}): C com {nos_ast(candidato)} nós")
                if ins(em(candidato, X(n)), sistema.T_em(X(n), X(n + 1)), z3.Not(em(candidato, X(n + 1)))):
                    anota(f"({n},{m}): C é invariante, safe")
                    return "safe", candidato, (n, m), iteracao

                majorante = candidato
                for _ in range(max_majorante):
                    try:
                        passo = z3.And(em(majorante, X(n)), sistema.T_em(X(n), Y(m)))
                        if not ins(passo, co_alcancavel):
                            break
                        novo = para_base(itp(passo, co_alcancavel), Y(m))
                        if ins(novo, z3.Not(majorante)):
                            anota(f"({n},{m}): majorante é invariante, safe")
                            return "safe", majorante, (n, m), iteracao
                    except SpacerFalhou:
                        if prazo_esgotado():
                            raise _Prazo
                        anota(f"({n},{m}): majorante abandonado (Spacer sem resposta)")
                        break
                    majorante = z3.simplify(z3.Or(majorante, novo))

                if iteracao % 2 == 1:
                    alcancavel = z3.And(alcancavel, sistema.T_em(X(n), X(n + 1)))
                    n += 1
                else:
                    co_alcancavel = z3.And(co_alcancavel, sistema.T_em(Y(m + 1), Y(m)))
                    m += 1
        except _Prazo:
            anota(f"({n},{m}): limite de {limite_s} s excedido")
            return "excedeu o limite", None, (n, m), iteracao
        except SpacerFalhou as erro:
            if prazo_esgotado():
                anota(f"({n},{m}): limite de {limite_s} s excedido")
                return "excedeu o limite", None, (n, m), iteracao
            anota(f"({n},{m}): sem resposta do solver ({erro})")
            return "unknown", None, (n, m), iteracao
        return "unknown", None, (n, m), max_iteracoes

    return itp_mc, nos_ast


@app.cell
def _(elimina_quantificadores, time, z3):
    def spacer_chc(sistema, timeout=30_000):
        """O SFOTS como CHCs lineares: I → P, P ∧ T → P', P ∧ E → ⊥."""
        P = z3.Function("P", *[z3.BoolSort()] * len(sistema.X), z3.BoolSort())
        solver = z3.SolverFor("HORN")
        solver.set("timeout", timeout)
        solver.add(z3.ForAll(sistema.X, z3.Implies(sistema.I, P(*sistema.X))),
                   z3.ForAll(sistema.X + sistema.Xp,
                             z3.Implies(z3.And(P(*sistema.X), sistema.T), P(*sistema.Xp))),
                   z3.ForAll(sistema.X, z3.Implies(z3.And(P(*sistema.X), sistema.E), z3.BoolVal(False))))
        inicio = time.time()
        resultado = solver.check()
        tempo = time.time() - inicio
        estatisticas = solver.statistics()
        valores = {chave: estatisticas.get_key_value(chave) for chave in estatisticas.keys()}
        invariante = None
        if resultado == z3.sat:
            invariante = elimina_quantificadores(solver.model().eval(P(*sistema.X)))
        res = {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[str(resultado)]
        if res == "unknown" and tempo * 1000 >= 0.95 * timeout:
            res = "excedeu o limite"
        return {"res": res, "tempo": tempo,
                "iteracoes": valores.get("SPACER max depth"), "lemas": valores.get("SPACER num lemmas"),
                "invariante": invariante}

    return (spacer_chc,)


@app.cell
def _(mo):
    mo.md(r"""
    ## 6–7. Variante com regeneração e comparação

    Corre-se o PDR, `itp_mc` e o Spacer sobre o mesmo `anel(N, regenera)` (a construção do SFOTS não é
    cronometrada). Medidas: tempo de parede; iterações (frames do PDR, iterações do `itp_mc` com o par $(n,m)$
    final, `SPACER max depth`); dimensão do invariante (nº de conjuntos do nível superior e nº de nós distintos da
    AST, depois de `z3.simplify`; a primeira medida engana quando o invariante é uma só fórmula grande).

    Cada algoritmo corre com um **limite de tempo** (constantes `LIMITE_PDR_S`, `LIMITE_ITP_S` e
    `TIMEOUT_SPACER_S`, no início da célula seguinte). Se o esgota, a tabela regista **excedeu o limite**, com o
    tempo escrito como `>limite`. Como o PDR só piora com $N$, depois de exceder o limite numa variante não volta a
    ser corrido para $N$ maiores dessa variante e a tabela regista **não corrido**. Nada disto é lido como `safe`
    nem como `unsafe`.
    """)
    return


@app.cell
def _(anel, bfs, e_invariante, executa_pdr, itp_mc, nos_ast, spacer_chc, time, z3):
    VALORES_N = [2, 3, 4, 5, 6]
    LIMITE_PDR_S = 60
    LIMITE_ITP_S = 120
    TIMEOUT_SPACER_S = 60

    def tamanho_invariante(invariante):
        simplificado = z3.simplify(invariante)
        conjuntos = len(simplificado.children()) if z3.is_and(simplificado) else 1
        return f"{conjuntos} conj. / {nos_ast(simplificado)} nós"

    def executa_algoritmos(N, regenera, correr_pdr=True):
        """Corre BFS, PDR, interpolantes e Spacer no mesmo SFOTS e valida os invariantes."""
        sistema = anel(N, regenera)
        acessiveis, profundidade = bfs(N, regenera)
        resultados = {"sistema": sistema, "bfs": "unsafe" if profundidade is not None else "safe",
                      "profundidade": profundidade}

        if correr_pdr:
            inicio = time.time()
            pdr = executa_pdr(sistema, limite_s=LIMITE_PDR_S)
            resultados["pdr"] = {"res": pdr["res"], "tempo": time.time() - inicio, "iteracoes": pdr["frames"],
                                 "detalhe": f"{pdr['obrigacoes']} obrigações", "invariante": pdr["invariante"],
                                 "caminho": pdr["caminho"]}
        else:
            resultados["pdr"] = {"res": "não corrido", "tempo": None, "iteracoes": None,
                                 "detalhe": "excedeu o limite com N menor", "invariante": None, "caminho": None}

        registo = []
        inicio = time.time()
        resultado, invariante, par, iteracoes = itp_mc(sistema, registo=registo, limite_s=LIMITE_ITP_S)
        resultados["itp"] = {"res": resultado, "tempo": time.time() - inicio, "iteracoes": iteracoes,
                             "detalhe": f"(n,m)=({par[0]},{par[1]}); "
                                        f"{sum('abandonado' in linha for linha in registo)} majorantes abandonados",
                             "invariante": invariante, "par": par, "registo": registo}

        spacer = spacer_chc(sistema, timeout=TIMEOUT_SPACER_S * 1000)
        resultados["spacer"] = {"res": spacer["res"], "tempo": spacer["tempo"], "iteracoes": spacer["iteracoes"],
                                "detalhe": f"{spacer['lemas']} lemas internos", "invariante": spacer["invariante"]}

        for algoritmo in ("pdr", "itp", "spacer"):
            invariante = resultados[algoritmo]["invariante"]
            resultados[algoritmo]["tamanho"] = None
            if invariante is not None:
                resultados[algoritmo]["tamanho"] = tamanho_invariante(invariante)
                resultados[algoritmo]["testes"] = e_invariante(sistema, invariante)
                resultados[algoritmo]["cobre_acessiveis"] = all(
                    z3.is_true(z3.simplify(z3.substitute(invariante, *[(x, z3.BoolVal(v))
                                                                       for x, v in zip(sistema.X, estado)])))
                    for estado in acessiveis)
        return resultados

    resultados_por_caso = {}
    pdr_ja_excedeu = {False: False, True: False}
    for N_corrida in VALORES_N:
        for regenera_corrida in (False, True):
            caso_corrida = executa_algoritmos(N_corrida, regenera_corrida,
                                              correr_pdr=not pdr_ja_excedeu[regenera_corrida])
            pdr_ja_excedeu[regenera_corrida] |= caso_corrida["pdr"]["res"] == "excedeu o limite"
            resultados_por_caso[(N_corrida, regenera_corrida)] = caso_corrida
    return LIMITE_ITP_S, LIMITE_PDR_S, TIMEOUT_SPACER_S, VALORES_N, resultados_por_caso


@app.cell
def _(LIMITE_ITP_S, LIMITE_PDR_S, TIMEOUT_SPACER_S, mo, resultados_por_caso):
    limites = {"pdr": LIMITE_PDR_S, "itp": LIMITE_ITP_S, "spacer": TIMEOUT_SPACER_S}
    linhas_comparacao = []
    for (N_tabela, regenera_tabela), caso in resultados_por_caso.items():
        for algoritmo, nome in (("pdr", "PDR (pdr_lia)"), ("itp", "interpolantes"), ("spacer", "Spacer")):
            dados = caso[algoritmo]
            testes = "—" if "testes" not in dados else ("✅" if all(dados["testes"].values()) else "❌")
            if dados["tempo"] is None:
                tempo_texto = "—"
            elif dados["res"] == "excedeu o limite":
                tempo_texto = f">{limites[algoritmo]}"
            else:
                tempo_texto = f"{dados['tempo']:.2f}"
            iteracoes_texto = "—" if dados["iteracoes"] is None else f"{dados['iteracoes']} ({dados['detalhe']})"
            linhas_comparacao.append(
                f"| {N_tabela} | {'com' if regenera_tabela else 'sem'} | {nome} | **{dados['res']}** | {caso['bfs']} | "
                f"{tempo_texto} | {iteracoes_texto} | {dados['tamanho'] or '—'} | {testes} |")
    mo.md("""
    | $N$ | regeneração | algoritmo | resultado | BFS | tempo (s) | iterações | dimensão do invariante | `e_invariante` |
    |---|---|---|---|---|---|---|---|---|
    """ + "\n    ".join(linhas_comparacao) + f"""

    A coluna BFS é a referência. A dimensão só se aplica a resultados `safe`. Limites: PDR {LIMITE_PDR_S} s,
    interpolantes {LIMITE_ITP_S} s, Spacer {TIMEOUT_SPACER_S} s. Nas iterações do PDR, os *frames* alcançados e as
    obrigações tratadas; nas dos interpolantes, as iterações, o par $(n,m)$ final e quantas vezes o Spacer não
    respondeu na rotina do majorante (e a tentativa foi abandonada).
    """)
    return


@app.cell
def _(mo, resultados_por_caso):
    respostas_definitivas, sem_resposta = 0, []
    for (N_valida, regenera_valida), caso_valida in resultados_por_caso.items():
        for algoritmo_valida in ("pdr", "itp", "spacer"):
            dados_valida = caso_valida[algoritmo_valida]
            if dados_valida["res"] in ("safe", "unsafe"):
                respostas_definitivas += 1
                assert dados_valida["res"] == caso_valida["bfs"], (N_valida, regenera_valida, algoritmo_valida)
            else:
                sem_resposta.append(f"{algoritmo_valida} ($N={N_valida}$, {'com' if regenera_valida else 'sem'}): "
                                    f"{dados_valida['res']}")
            if dados_valida["invariante"] is not None:
                assert all(dados_valida["testes"].values()) and dados_valida["cobre_acessiveis"]
        if caso_valida["itp"]["res"] == "unsafe":
            assert sum(caso_valida["itp"]["par"]) >= caso_valida["profundidade"]
    mo.md(f"""
    **Validações automáticas.** Das {3 * len(resultados_por_caso)} execuções ({len(resultados_por_caso)} casos × 3
    algoritmos), {respostas_definitivas} deram resposta definitiva e **todas** coincidem com a BFS (logo os algoritmos
    concordam entre si); as restantes {len(sem_resposta)} esgotaram o limite de tempo ou não foram corridas e não
    entram na comparação: {'; '.join(sem_resposta) if sem_resposta else 'nenhuma'}. Todo invariante devolvido passa nos
    três testes de `e_invariante` e contém todos os estados acessíveis. Nos casos inseguros o par $(n,m)$ do `itp_mc`
    tem $n+m\\ge$ profundidade mínima do erro.
    """)
    return


@app.cell
def _(mo, nos_ast, resultados_por_caso, z3):
    caso_2 = resultados_por_caso[(2, False)]
    invariante_pdr = caso_2["pdr"]["invariante"]
    lemas_pdr = invariante_pdr.children() if z3.is_and(invariante_pdr) else [invariante_pdr]
    invariante_itp, invariante_spacer = caso_2["itp"]["invariante"], caso_2["spacer"]["invariante"]
    em_bloco = lambda texto: mo.md("```\n" + texto + "\n```")
    mo.vstack([
        mo.md(f"""
    **Invariantes para $N=2$ (sem regeneração).** Nenhuma fórmula está truncada: as grandes mostram-se só pelo
    tamanho, e completas nos painéis abaixo.

    - **PDR:** {len(lemas_pdr)} lemas e {caso_2['pdr']['iteracoes']} frames. Já em booleanos (`para_booleano`), por
      isso `c0` e não `1 <= If(c0, 1, 0)`. Mostram-se os 6 primeiros lemas (de {len(lemas_pdr)}):
    ```
    {chr(10).join(str(lema) for lema in lemas_pdr[:6])}
    ```
    - **Interpolantes:** terminou em $(n,m)=${caso_2['itp']['par']}, invariante com {nos_ast(invariante_itp)} nós.
    - **Spacer:** invariante com {nos_ast(invariante_spacer)} nós.

    Os três são invariantes indutivos que separam $\\mathsf I$ de $\\mathsf E$, mas são diferentes entre si.
    """),
        mo.accordion({
            "PDR: todos os lemas": em_bloco("\n".join(str(lema) for lema in lemas_pdr)),
            "Interpolantes: invariante completo": em_bloco(str(invariante_itp)),
            "Spacer: invariante completo": em_bloco(str(invariante_spacer)),
            "Registo do itp_mc (completo)": em_bloco("\n".join(caso_2["itp"]["registo"])),
        }),
    ])
    return


@app.cell
def _(mo, resultados_por_caso):
    caso_regenera = resultados_por_caso[(2, True)]
    caminho_pdr = caso_regenera["pdr"]["caminho"] or []
    mo.md(f"""
    **Variante com regeneração ($N=2$).** PDR: `{caso_regenera['pdr']['res']}`, com o caminho `{' → '.join(caminho_pdr)}`.
    Interpolantes: `{caso_regenera['itp']['res']}` com $(n,m)={caso_regenera['itp']['par']}$, isto é, um traço de
    {sum(caso_regenera['itp']['par'])} transições (igual à BFS: {caso_regenera['profundidade']}). Spacer:
    `{caso_regenera['spacer']['res']}`. O traço de erro do BMC, com regra e processo por passo, está na §2.
    """)
    return


@app.cell
def _(bfs, itertools, mo, resultados_por_caso, z3):
    linhas_estados, contagens_estados, acessiveis_estados, binarias_spacer = [], {}, {}, None
    for N_est in (2, 3):
        caso_est = resultados_por_caso[(N_est, False)]
        sistema_est = caso_est["sistema"]
        acessiveis_estados[N_est] = len(bfs(N_est, False)[0])
        assert acessiveis_estados[N_est] == 3 * N_est * 2 ** (N_est - 1)
        for algoritmo_est, nome_est in (("pdr", "PDR"), ("itp", "interpolantes"), ("spacer", "Spacer")):
            invariante_est = caso_est[algoritmo_est]["invariante"]
            if invariante_est is None:
                continue
            contagens_estados[(N_est, algoritmo_est)] = sum(
                z3.is_true(z3.simplify(z3.substitute(invariante_est, *[(x, z3.BoolVal(v))
                                                                      for x, v in zip(sistema_est.X, estado)])))
                for estado in itertools.product([False, True], repeat=3 * N_est))
            linhas_estados.append(f"| {N_est} | {nome_est} | {contagens_estados[(N_est, algoritmo_est)]} | "
                                  f"{acessiveis_estados[N_est]} | {2 ** (3 * N_est)} |")
            if algoritmo_est == "spacer" and N_est == 3:
                lemas_est = invariante_est.children() if z3.is_and(invariante_est) else [invariante_est]
                binarias_spacer = all(z3.is_or(lema) and lema.num_args() == 2 and all(z3.is_not(a) for a in lema.children())
                                      for lema in lemas_est)
    itp_igual_a_R = all(contagens_estados[(N_est, "itp")] == acessiveis_estados[N_est]
                        for N_est in (2, 3) if (N_est, "itp") in contagens_estados)
    mo.md("""
    ### Quantos estados admite cada invariante?

    Contagem exaustiva (todos os $2^{3N}$ estados) de quantos estados satisfazem o invariante devolvido por cada
    algoritmo (sem regeneração), contra os estados acessíveis $3N\\cdot2^{N-1}$ da BFS:

    | $N$ | algoritmo | estados do invariante | estados acessíveis | estados possíveis |
    |---|---|---|---|---|
    """ + "\n    ".join(linhas_estados) + """

    Todo invariante contém os acessíveis (já validado acima). """ + (
        "O dos interpolantes tem **exatamente** os estados acessíveis: é o menor invariante possível, mas descrito "
        "estado a estado. " if itp_igual_a_R else
        "O dos interpolantes tem estados a mais do que os acessíveis. ") + (
        "O do Spacer admite alguns estados inacessíveis, mas para $N=3$ é um conjunto de cláusulas binárias, uma "
        "fórmula muito menor." if binarias_spacer else
        "O do Spacer admite alguns estados inacessíveis em troca de uma fórmula menor."))
    return (itp_igual_a_R,)


@app.cell
def _(LIMITE_ITP_S, LIMITE_PDR_S, TIMEOUT_SPACER_S, VALORES_N, mo, nos_ast, resultados_por_caso, z3):
    import matplotlib.pyplot as plt

    limites_grafico = {"pdr": LIMITE_PDR_S, "itp": LIMITE_ITP_S, "spacer": TIMEOUT_SPACER_S}
    estilo_grafico = {"pdr": ("PDR (pdr_lia)", "#c0392b"), "itp": ("interpolantes", "#2471a3"),
                      "spacer": ("Spacer", "#1e8449")}
    figura_escala, (eixo_tempo, eixo_nos) = plt.subplots(1, 2, figsize=(11, 4))
    for algoritmo_grafico, (nome_grafico, cor_grafico) in estilo_grafico.items():
        pontos_tempo, pontos_nos, pontos_limite = [], [], []
        for N_grafico in VALORES_N:
            dados_grafico = resultados_por_caso[(N_grafico, False)][algoritmo_grafico]
            if dados_grafico["res"] == "excedeu o limite":
                pontos_limite.append((N_grafico, limites_grafico[algoritmo_grafico]))
            elif dados_grafico["res"] == "safe":
                pontos_tempo.append((N_grafico, max(dados_grafico["tempo"], 1e-3)))
                pontos_nos.append((N_grafico, nos_ast(z3.simplify(dados_grafico["invariante"]))))
        if pontos_tempo:
            eixo_tempo.plot(*zip(*pontos_tempo), "o-", color=cor_grafico, label=nome_grafico)
            eixo_nos.plot(*zip(*pontos_nos), "o-", color=cor_grafico, label=nome_grafico)
        if pontos_limite:
            eixo_tempo.plot(*zip(*pontos_limite), "x", color=cor_grafico, markersize=10,
                            label=f"{nome_grafico}: excedeu o limite")
    eixo_tempo.set(yscale="log", xlabel="N", ylabel="tempo (s)", title="Tempo de execução (sem regeneração)")
    eixo_nos.set(yscale="log", xlabel="N", ylabel="nós da fórmula", title="Dimensão do invariante")
    for eixo_grafico in (eixo_tempo, eixo_nos):
        eixo_grafico.set_xticks(list(VALORES_N))
        eixo_grafico.grid(alpha=0.3)
        eixo_grafico.legend()
    plt.tight_layout()
    mo.vstack([mo.md("**Escala com $N$** (variante segura; $\\times$ = excedeu o limite de tempo)"), figura_escala])
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 8. Bónus: invariante à mão e $k$-indução reforçada

    $$\mathrm{Inv}\equiv\Big(\sum_it_i=1\Big)\land\bigwedge_i(c_i\to t_i)$$

    - $\mathsf I\Rightarrow\mathrm{Inv}$: só $t_0$ está aceso e ninguém está em $c$.
    - Indutivo: *pedir* e *entrar* não alteram $t$ (e *entrar* só acende $c_i$ com $t_i$ aceso); *sair* e *passar*
      apagam $t_i$ e acendem $t_{i+1}$; em *sair* apaga-se $c_i$ e como só $t_i$ estava aceso, os outros $c_j$
      estão falsos.
    - $\mathrm{Inv}\Rightarrow\neg\mathsf E$: dois $c$ acesos exigiriam dois $t$ acesos.

    Com $P'\equiv\neg\mathsf E\land\mathrm{Inv}$ o passo indutivo fecha com $k=1$. Com regeneração $\mathrm{Inv}$ não é
    indutivo (*regenerar* acende um segundo $t$).
    """)
    return


@app.cell
def _(anel, e_invariante, k_inducao, mo, time, z3):
    def invariante_a_mao(sistema):
        """Um só testemunho e quem está na secção crítica tem o testemunho."""
        um_testemunho = z3.PbEq([(sistema.X[sistema.indice(i, "t")], 1) for i in range(sistema.N)], 1)
        critica_implica_testemunho = [z3.Implies(sistema.X[sistema.indice(i, "c")], sistema.X[sistema.indice(i, "t")])
                                      for i in range(sistema.N)]
        return z3.And(um_testemunho, *critica_implica_testemunho)

    linhas_a_mao, tempos_mao = [], []
    for N_mao in (2, 3, 4, 5, 6):
        for regenera_mao in (False, True):
            inicio_mao = time.time()
            sistema_mao = anel(N_mao, regenera_mao)
            inv_mao = invariante_a_mao(sistema_mao)
            testes_mao = e_invariante(sistema_mao, inv_mao)
            reforcada = lambda X, s=sistema_mao, inv=inv_mao: z3.And(
                z3.Not(s.E_em(X)), z3.substitute(inv, *zip(s.X, X)))
            k1_reforcada = k_inducao(sistema_mao, 1, reforcada)
            k1_simples = k_inducao(sistema_mao, 1)
            if not regenera_mao:
                assert all(testes_mao.values()) and k1_reforcada["passo"] == "unsat"
                assert k1_reforcada["base"] == "unsat" and k1_simples["passo"] == "sat"
            else:
                assert not testes_mao["inv ∧ T ∧ ¬inv'"] and k1_reforcada["passo"] == "sat"
            tempos_mao.append(time.time() - inicio_mao)
            linhas_a_mao.append(
                f"| {N_mao} | {'com' if regenera_mao else 'sem'} | {'✅' if all(testes_mao.values()) else '❌'} | "
                f"{'✅' if k1_simples['passo'] == 'unsat' else '❌'} | "
                f"{'✅' if k1_reforcada['base'] == 'unsat' and k1_reforcada['passo'] == 'unsat' else '❌'} | "
                f"{tempos_mao[-1]:.2f} |")
    mo.md("""
    | $N$ | regeneração | `e_invariante(Inv)` | $k=1$ com $\\neg\\mathsf E$ | $k=1$ com $\\neg\\mathsf E\\land\\mathrm{Inv}$ | tempo (s) |
    |---|---|---|---|---|---|
    """ + "\n    ".join(linhas_a_mao) + f"""

    Sem regeneração, $\\mathrm{{Inv}}$ é indutivo e a $k$-indução reforçada fecha com $k=1$ até $N=6$ (cada linha da
    tabela custa no máximo {max(tempos_mao):.2f} s, contra a pesquisa do invariante pelos algoritmos da comparação).
    Com regeneração falha precisamente a indução.
    """)
    return


@app.cell
def _(LIMITE_PDR_S, VALORES_N, itp_igual_a_R, mo, nos_ast, resultados_por_caso, z3):
    def nos_do_invariante(N, algoritmo):
        invariante = resultados_por_caso[(N, False)][algoritmo]["invariante"]
        return None if invariante is None else nos_ast(z3.simplify(invariante))

    def lista_de_nos(algoritmo):
        return ", ".join(f"$N={N}$: {nos_do_invariante(N, algoritmo)}" for N in VALORES_N
                         if nos_do_invariante(N, algoritmo) is not None)

    nos_itp = [nos_do_invariante(N, "itp") for N in VALORES_N if nos_do_invariante(N, "itp") is not None]
    razoes_itp = [b / a for a, b in zip(nos_itp, nos_itp[1:])
                  if a is not None and b is not None and a != 0]
    texto_razao = (f"cresce cerca de $\\times{sum(razoes_itp) / len(razoes_itp):.1f}$ por cada processo a mais"
                   if razoes_itp else "cresce com $N$")
    excessos_pdr = sorted({N for (N, _), caso in resultados_por_caso.items() if caso["pdr"]["res"] == "excedeu o limite"})
    texto_pdr = (f"Excedeu o limite de {LIMITE_PDR_S} s a partir de $N={excessos_pdr[0]}$, e é o primeiro dos três a "
                 f"deixar de responder." if excessos_pdr
                 else f"Respondeu dentro do limite de {LIMITE_PDR_S} s em todos os $N$ da tabela.")
    mo.md(f"""
    ## 9. Análise dos resultados

    **Spacer direto.** Dimensão do invariante (nós), sem regeneração: {lista_de_nos("spacer")}. Cresce de forma
    aproximadamente quadrática: para $N=3$ são as cláusulas binárias $\\neg(a\\land b)$ sobre todos os pares de átomos de
    $\\{{t_i\\}}\\cup\\{{c_i\\}}$, exceto o par $c_i,t_i$ do mesmo processo (no máximo um desses átomos pode valer).
    É uma fórmula compacta que implica $\\neg\\mathsf E$ e é indutiva, ainda que admita alguns estados inacessíveis.
    O Spacer chega-lhe porque generaliza os lemas com indução relativa, em vez de descrever o conjunto de estados.

    **Interpolantes e invariantes.** Dimensão do invariante (nós): {lista_de_nos("itp")}; {texto_razao}.
    """ + ("Para $N=2,3$ o invariante tem exatamente os estados acessíveis (secção anterior). "
           if itp_igual_a_R else "") + f"""O Spacer devolve interpolantes muito
    fortes (perto da imagem exata de $A$), e a rotina do majorante acumula-os até ao ponto fixo, por isso o resultado é
    uma descrição do conjunto de estados acessíveis, que cresce exponencialmente com $N$, e não o invariante lógico de
    tamanho polinomial. O algoritmo está correto. O que não controlamos é o interpolante escolhido: um mais fraco
    daria um majorante menor.

    **PDR (`pdr_lia.py`).** {texto_pdr} Causas prováveis do custo elevado: trabalha
    com inteiros 0/1, e os cubos gerados são desigualdades em vez de literais booleanos; a generalização não usa
    indução relativa; as obrigações de prova são tratadas sem prioridades nem reutilização; e cada consulta cria um
    solver novo. Os lemas que aprende são cubos longos que excluem poucos estados de cada vez, em vez das cláusulas
    binárias do Spacer.

    **Em resumo.** Os três dão a mesma resposta (a da BFS) e invariantes verificáveis, e na variante insegura também
    concordam. A diferença está na **generalização**: o Spacer encontra o invariante compacto, os outros dois produzem
    descrições do conjunto de estados que crescem muito mais depressa com $N$.
    """)
    return


@app.cell
def _(LIMITE_ITP_S, LIMITE_PDR_S, TIMEOUT_SPACER_S, VALORES_N, mo, resultados_por_caso):
    casos = resultados_por_caso
    respondeu = lambda caso, algoritmo: caso[algoritmo]["res"] in ("safe", "unsafe")
    primeiro_excesso = lambda algoritmo: min([N for (N, _), caso in casos.items()
                                              if caso[algoritmo]["res"] == "excedeu o limite"], default=None)
    maior_N = lambda algoritmo: max([N for N in VALORES_N
                                     if all(respondeu(casos[(N, regenera)], algoritmo) for regenera in (False, True))],
                                    default=None)
    N_todos = max([N for N in VALORES_N
                   if all(respondeu(casos[(N, regenera)], a) for regenera in (False, True)
                          for a in ("pdr", "itp", "spacer"))], default=None)
    tempos_todos = {a: sum(casos[(N_todos, regenera)][a]["tempo"] for regenera in (False, True))
                    for a in ("pdr", "itp", "spacer")}
    mais_lento, mais_rapido = max(tempos_todos, key=lambda algoritmo: tempos_todos[algoritmo]), min(
        tempos_todos, key=lambda algoritmo: tempos_todos[algoritmo]
    )
    nomes_algoritmos = {"pdr": "o PDR", "itp": "os interpolantes", "spacer": "o Spacer direto"}
    abandonados = sum("abandonado" in linha for caso in casos.values() for linha in caso["itp"]["registo"])
    excesso_pdr, excesso_itp = primeiro_excesso("pdr"), primeiro_excesso("itp")
    mo.md(f"""
    ## Conclusões

    - O SFOTS `anel(N, regenera)` foi validado contra regras em Python em todos os estados ($N=2,3$).
    - A $k$-indução com $\\neg\\mathsf E$ falha no passo indutivo (contra-exemplos com um número de testemunhos
      diferente de um, inacessíveis); só fecha em casos pequenos (§3). Com $\\sum t_i=1\\land\\bigwedge(c_i\\to t_i)$
      fecha com $k=1$ (§8).
    - PDR, interpolantes e Spacer concordam entre si e com a BFS em todas as respostas definitivas; os invariantes
      passam em `e_invariante`.
    - **Escala (tabela da §6–7).** Os três algoritmos respondem em todos os casos até $N={N_todos}$. Com limite de
      {LIMITE_PDR_S} s, o PDR deixa de responder em $N={excesso_pdr}$ e só respondeu até $N={maior_N('pdr')}$; os
      interpolantes responderam até $N={maior_N('itp')}$ (primeiro excesso do limite de {LIMITE_ITP_S} s:
      {'nenhum' if excesso_itp is None else f'$N={excesso_itp}$'}); o Spacer direto até $N={maior_N('spacer')}$
      (limite {TIMEOUT_SPACER_S} s). Em $N={N_todos}$, {nomes_algoritmos[mais_lento]} foi o mais lento
      ({tempos_todos[mais_lento]:.1f} s no total das duas variantes) e {nomes_algoritmos[mais_rapido]} o mais rápido
      ({tempos_todos[mais_rapido]:.2f} s). Por isso o limite razoável para comparar **os três** é $N={N_todos}$; para
      $N$ maiores só se comparam interpolantes e Spacer.
    - Na rotina do majorante do `itp_mc`, o Spacer não respondeu {abandonados} vez(es) em todos os casos da tabela
      (cada uma abandona só essa tentativa).
    - A regeneração torna o sistema inseguro: os algoritmos que respondem detetam-no e o BMC dá um traço de 5 passos
      (§2).
    - Não feito: PDR proposicional com `pysmt` e as variantes de dois testemunhos ou anel bidirecional.
    """)
    return

@app.cell
def _(mo):
    mo.md(r"""
    ## Uso de IA


    | Pergunta | Resposta |
    |---|---|
    | Que ferramentas de IA foram usadas (nome e versão/modelo)? | Usou se o Github Copilot e ChatGPT |
    | Em que partes do trabalho (modelação, código, testes, texto do relatório, revisão)? | O Github Copilot foi usado para gerar texto do relatório e na resolução de problemas. O ChatGPT ajudou na explicação dos conceitos mais complexos e na estrutura geral do trabalho |
    | Que *prompts* ou pedidos principais foram feitos? | Sugestoes de melhorias. As prompts foram, na essencia, outputs de bugs ou sugestoes diretas do modelo de IA. Ver links no relatorio. |
    | Que partes do trabalho foram feitas sem IA? | A logica por tras foi feita pelos dois elementos do grupo (CHC, regras, CFAs...) |

    **Declaração de responsabilidade:** *Nos, Luis Martins e Lucas Ferreira, assumimos a responsabilidade por todo o conteúdo deste notebook. Consideramos que o uso da IA foi ético e respeitou os princípios de integridade académica.*
    
    **Links de referência:** 
    -    [ChatGPT](https://chatgpt.com/share/6b0eecc8-673c-83eb-9d85-0a494bff94f2)
    """)
    return

if __name__ == "__main__":
    app.run()