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
    mo.md("""
    Em todos os $2^{3N}$ estados, $\\mathsf T$, $\\mathsf I$ e $\\mathsf E$ do Z3 coincidem com as regras em Python:

    | $N$ | variante | estados possíveis | acessíveis (BFS) | profundidade mínima do erro | coincide |
    |---|---|---|---|---|---|
    """ + "\n".join(linhas_validacao) + """

    Os estados acessíveis são uma pequena parte dos possíveis (ex.: 36 em 512 para $N=3$), o que explica o
    comportamento da $k$-indução.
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
def _(anel, bfs, bmc, eh_traco, mo, tabela_traco):
    linhas_bmc = []
    for N_bmc in (2, 3, 4):
        for regenera_bmc in (False, True):
            sistema_bmc = anel(N_bmc, regenera_bmc)
            traco_bmc = bmc(sistema_bmc, 10)
            _, profundidade_bfs = bfs(N_bmc, regenera_bmc)
            if traco_bmc is None:
                assert profundidade_bfs is None
            else:
                assert len(traco_bmc) - 1 == profundidade_bfs and eh_traco(sistema_bmc, traco_bmc)
            linhas_bmc.append(f"| {N_bmc} | {'com' if regenera_bmc else 'sem'} | "
                              f"{'—' if traco_bmc is None else len(traco_bmc) - 1} | "
                              f"{'—' if profundidade_bfs is None else profundidade_bfs} | ✅ |")
    sistema_regenera = anel(3, True)
    traco_regenera = bmc(sistema_regenera, 10)
    mo.md("""
    | $N$ | regeneração | passos do traço (BMC, $K=10$) | profundidade mínima (BFS) | traço válido e igual à BFS |
    |---|---|---|---|---|
    """ + "\n".join(linhas_bmc) + """

    Sem regeneração o BMC não encontra erro até $K=10$ (o que não prova segurança). Com regeneração o traço
    mais curto tem 5 passos para qualquer $N$. Para $N=3$ (`W` espera, `C` secção crítica, `T` testemunho):

    """ + tabela_traco(sistema_regenera, traco_regenera) + """

    O processo 1 pede e regenera um segundo testemunho e entra; o processo 0 pede e entra com o original:
    dois processos na secção crítica.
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
    def k_inducao(sistema, k, propriedade=None):
        """Devolve dict(base, passo, contra_exemplo); 'unsat' = prova, 'sat' = falha."""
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

        resultado_passo, contra_exemplo = solver_passo.check(), None
        if resultado_passo == z3.sat:
            modelo = solver_passo.model()
            contra_exemplo = [tuple(bool(z3.is_true(modelo.eval(x, model_completion=True))) for x in estado)
                              for estado in estados_passo]
        return {"base": str(solver_base.check()), "passo": str(resultado_passo), "contra_exemplo": contra_exemplo}

    return (k_inducao,)


@app.cell
def _(anel, bfs, k_inducao, mo, mostra_estado, regras_do_passo):
    linhas_kind = []
    for N_kind in (2, 3, 4):
        resultados_kind = [k_inducao(anel(N_kind), k) for k in range(1, 7)]
        assert all(r["base"] == "unsat" for r in resultados_kind)
        linhas_kind.append(f"| {N_kind} | " + " | ".join(
            f"base {'✅' if r['base'] == 'unsat' else '❌'} / passo {'✅' if r['passo'] == 'unsat' else '❌'}"
            for r in resultados_kind) + " |")

    sistema_kind = anel(2)
    contra_exemplo_kind = k_inducao(sistema_kind, 2)["contra_exemplo"]
    acessiveis_kind, _ = bfs(2, False)
    assert all(estado not in acessiveis_kind for estado in contra_exemplo_kind)
    linhas_contra_exemplo = [
        f"| X_{j} | `{mostra_estado(sistema_kind, estado)}` | {sum(estado[3 * i + 2] for i in range(2))} | "
        f"{'—' if j == 0 else ', '.join(regras_do_passo(sistema_kind, contra_exemplo_kind[j - 1], estado))} |"
        for j, estado in enumerate(contra_exemplo_kind)]
    mo.md("""
    | $N$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ |
    |---|---|---|---|---|---|---|
    """ + "\n".join(linhas_kind) + """

    O caso base passa sempre (o sistema é seguro). O passo indutivo falha para $k\\le4$ com $N=2$ e fecha a partir
    de $k=5$; com $N=3$ e $N=4$ falha em todos os $k\\le6$ testados.

    **Contra-exemplo ao passo indutivo ($N=2$, $k=2$):**

    | estado | valores | nº de testemunhos | regra |
    |---|---|---|---|
    """ + "\n".join(linhas_contra_exemplo) + f"""

    $\\mathsf X_0$ tem dois testemunhos e não está entre os {len(acessiveis_kind)} estados acessíveis da BFS: as
    regras só movem o testemunho (*sair*, *passar*) e nunca criam outro, logo $\\sum_it_i=1$ em todo o estado
    acessível. $\\neg\\mathsf E$ não fala de testemunhos e por isso não é $k$-indutiva com $k$ pequeno. Falta um
    invariante mais forte (§5 e §8).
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
    domínio. O invariante inteiro volta a booleano substituindo $x_b$ por `If(b, 1, 0)` e é verificado por
    `e_invariante` (§5).
    """)
    return


@app.cell
def _():
    import pdr_lia 
    _, definicoes_pdr = pdr_lia.app.run()
    PDR, CFA_PDR = definicoes_pdr["PDR"], definicoes_pdr["CFA"]
    return CFA_PDR, PDR


@app.cell
def _(CFA_PDR, PDR, z3):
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

    def executa_pdr(sistema, max_obrigacoes=200_000):
        """Corre o PDR. Devolve dict(res, frames, obrigacoes, invariante booleano, caminho)."""
        cfa, inteiros = traduz_para_cfa(sistema)
        pdr = PDR(cfa, max_N=30, max_passos=max_obrigacoes)
        resultado, testemunho = pdr.resolve()
        invariante = None
        if resultado == "sat":
            para_booleanos = [(x, z3.If(b, 1, 0)) for x, b in zip(inteiros, sistema.X)]
            invariante = z3.simplify(z3.substitute(testemunho["do"], *para_booleanos))
        return {"res": {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[resultado], "frames": pdr.N,
                "obrigacoes": pdr.passos, "invariante": invariante,
                "caminho": testemunho if resultado == "unsat" else None}

    return (executa_pdr,)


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

    def elimina_quantificadores(formula):
        """Elimina quantificadores com qe e simplifica."""
        if not tem_quantificador(formula):
            return z3.simplify(formula)
        objetivo = z3.Goal()
        objetivo.add(formula)
        tatica = z3.TryFor(z3.Then("qe", "ctx-solver-simplify"), 10_000)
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
        return elimina_quantificadores(solver.model().eval(predicado(*comuns)))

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
def _(SpacerFalhou, insatisfazivel, interpolante, z3):
    def itp_mc(sistema, max_iteracoes=20, max_majorante=8, registo=None):
        """Devolve (resultado, invariante ou None, (n, m), iterações); resultado: safe, unsafe ou unknown."""
        X = lambda i: sistema.estado(f"X{i}")
        Y = lambda j: sistema.estado(f"Y{j}")
        em = lambda formula, estado: z3.substitute(formula, *zip(sistema.X, estado))
        para_base = lambda formula, estado: z3.substitute(formula, *zip(estado, sistema.X))
        iguais = lambda a, b: z3.And([x == y for x, y in zip(a, b)])
        anota = registo.append if registo is not None else (lambda texto: None)

        n = m = 0
        alcancavel, co_alcancavel = sistema.I_em(X(0)), sistema.E_em(Y(0))
        for iteracao in range(1, max_iteracoes + 1):
            juncao = z3.And(alcancavel, iguais(X(n), Y(m)))
            if not insatisfazivel(juncao, co_alcancavel):
                anota(f"({n},{m}): Q é sat, unsafe")
                return "unsafe", None, (n, m), iteracao
            try:
                candidato = para_base(interpolante(juncao, co_alcancavel), Y(m))
            except SpacerFalhou as erro:
                anota(f"({n},{m}): interpolante falhou ({erro})")
                return "unknown", None, (n, m), iteracao
            anota(f"({n},{m}): C = {str(candidato)[:80]}")
            if insatisfazivel(em(candidato, X(n)), sistema.T_em(X(n), X(n + 1)),
                              z3.Not(em(candidato, X(n + 1)))):
                anota(f"({n},{m}): C é invariante, safe")
                return "safe", candidato, (n, m), iteracao

            majorante = candidato
            for _ in range(max_majorante):
                passo = z3.And(em(majorante, X(n)), sistema.T_em(X(n), Y(m)))
                if not insatisfazivel(passo, co_alcancavel):
                    break
                try:
                    novo = para_base(interpolante(passo, co_alcancavel), Y(m))
                except SpacerFalhou:
                    anota(f"({n},{m}): majorante abandonado (Spacer sem resposta)")
                    break
                if insatisfazivel(novo, z3.Not(majorante)):
                    anota(f"({n},{m}): majorante é invariante, safe")
                    return "safe", majorante, (n, m), iteracao
                majorante = z3.simplify(z3.Or(majorante, novo))

            if iteracao % 2 == 1:
                alcancavel = z3.And(alcancavel, sistema.T_em(X(n), X(n + 1)))
                n += 1
            else:
                co_alcancavel = z3.And(co_alcancavel, sistema.T_em(Y(m + 1), Y(m)))
                m += 1
        return "unknown", None, (n, m), max_iteracoes

    return (itp_mc,)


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
        return {"res": {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[str(resultado)], "tempo": tempo,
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
    O PDR didático demora minutos a partir de $N=4$; altere `VALORES_N` para o incluir.
    """)
    return


@app.cell
def _(
    anel, bfs, e_invariante, executa_pdr, itp_mc, spacer_chc, time, z3,
):
    VALORES_N = [2, 3]

    def tamanho_invariante(invariante):
        simplificado = z3.simplify(invariante)
        nos, pendentes = set(), [simplificado]
        while pendentes:
            expressao = pendentes.pop()
            if expressao not in nos:
                nos.add(expressao)
                pendentes.extend(expressao.children())
        conjuntos = len(simplificado.children()) if z3.is_and(simplificado) else 1
        return f"{conjuntos} conj. / {len(nos)} nós"

    def executa_algoritmos(N, regenera):
        """Corre BFS, PDR, interpolantes e Spacer no mesmo SFOTS e valida os invariantes."""
        sistema = anel(N, regenera)
        acessiveis, profundidade = bfs(N, regenera)
        resultados = {"sistema": sistema, "bfs": "unsafe" if profundidade is not None else "safe",
                      "profundidade": profundidade}

        inicio = time.time()
        pdr = executa_pdr(sistema)
        resultados["pdr"] = {"res": pdr["res"], "tempo": time.time() - inicio, "iteracoes": pdr["frames"],
                             "detalhe": f"{pdr['obrigacoes']} obrigações", "invariante": pdr["invariante"],
                             "caminho": pdr["caminho"]}

        registo = []
        inicio = time.time()
        resultado, invariante, par, iteracoes = itp_mc(sistema, registo=registo)
        resultados["itp"] = {"res": resultado, "tempo": time.time() - inicio, "iteracoes": iteracoes,
                             "detalhe": f"(n,m)=({par[0]},{par[1]})", "invariante": invariante, "par": par,
                             "registo": registo}

        spacer = spacer_chc(sistema)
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

    resultados_por_caso = {(N, regenera): executa_algoritmos(N, regenera)
                           for N in VALORES_N for regenera in (False, True)}
    return (resultados_por_caso,)


@app.cell
def _(mo, resultados_por_caso):
    linhas_comparacao = []
    for (N_tabela, regenera_tabela), caso in resultados_por_caso.items():
        for algoritmo, nome in (("pdr", "PDR (pdr_lia)"), ("itp", "interpolantes"), ("spacer", "Spacer")):
            dados = caso[algoritmo]
            testes = "—" if "testes" not in dados else ("✅" if all(dados["testes"].values()) else "❌")
            linhas_comparacao.append(
                f"| {N_tabela} | {'com' if regenera_tabela else 'sem'} | {nome} | **{dados['res']}** | {caso['bfs']} | "
                f"{dados['tempo']:.2f} | {dados['iteracoes']} ({dados['detalhe']}) | {dados['tamanho'] or '—'} | {testes} |")
    mo.md("""
    | $N$ | regeneração | algoritmo | resultado | BFS | tempo (s) | iterações | dimensão do invariante | `e_invariante` |
    |---|---|---|---|---|---|---|---|---|
    """ + "\n".join(linhas_comparacao) + """

    A coluna BFS é a referência. A dimensão só se aplica a resultados `safe`.
    """)
    return


@app.cell
def _(mo, resultados_por_caso):
    for (N_valida, regenera_valida), caso_valida in resultados_por_caso.items():
        for algoritmo_valida in ("pdr", "itp", "spacer"):
            dados_valida = caso_valida[algoritmo_valida]
            assert dados_valida["res"] == caso_valida["bfs"], (N_valida, regenera_valida, algoritmo_valida)
            if dados_valida["invariante"] is not None:
                assert all(dados_valida["testes"].values()) and dados_valida["cobre_acessiveis"]
        if caso_valida["itp"]["res"] == "unsafe":
            assert sum(caso_valida["itp"]["par"]) >= caso_valida["profundidade"]
    mo.md(f"""
    **Validações automáticas** (passam nos {len(resultados_por_caso)} casos): os três algoritmos concordam entre si e
    com a BFS; todo invariante devolvido passa nos três testes de `e_invariante` e contém todos os estados
    acessíveis; nos casos inseguros o par $(n,m)$ do `itp_mc` tem $n+m\\ge$ profundidade mínima do erro.
    """)
    return


@app.cell
def _(mo, resultados_por_caso, z3):
    caso_2 = resultados_por_caso[(2, False)]
    invariante_pdr = z3.simplify(caso_2["pdr"]["invariante"])
    lemas_pdr = invariante_pdr.children() if z3.is_and(invariante_pdr) else [invariante_pdr]
    mo.md(f"""
    **Invariantes para $N=2$ (sem regeneração).**

    PDR: {len(lemas_pdr)} lemas, {caso_2['pdr']['iteracoes']} frames. Primeiros lemas:
    ```
    {chr(10).join(str(lema) for lema in lemas_pdr[:6])}
    ```
    Interpolantes: terminou em $(n,m)=${caso_2['itp']['par']}, com o invariante (sobre as variáveis base)
    `{str(caso_2['itp']['invariante'])[:600]}`

    Spacer: `{str(caso_2['spacer']['invariante'])[:500]}`

    Os três são invariantes indutivos que separam $\\mathsf I$ de $\\mathsf E$, mas são diferentes entre si.
    Registo do `itp_mc`:
    ```
    {chr(10).join(caso_2['itp']['registo'])}
    ```
    """)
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
def _(anel, e_invariante, k_inducao, mo, z3):
    def invariante_a_mao(sistema):
        """Um só testemunho e quem está na secção crítica tem o testemunho."""
        um_testemunho = z3.PbEq([(sistema.X[sistema.indice(i, "t")], 1) for i in range(sistema.N)], 1)
        critica_implica_testemunho = [z3.Implies(sistema.X[sistema.indice(i, "c")], sistema.X[sistema.indice(i, "t")])
                                      for i in range(sistema.N)]
        return z3.And(um_testemunho, *critica_implica_testemunho)

    linhas_a_mao = []
    for N_mao in (2, 3, 4, 5, 6):
        for regenera_mao in (False, True):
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
            linhas_a_mao.append(
                f"| {N_mao} | {'com' if regenera_mao else 'sem'} | {'✅' if all(testes_mao.values()) else '❌'} | "
                f"{'✅' if k1_simples['passo'] == 'unsat' else '❌'} | "
                f"{'✅' if k1_reforcada['base'] == 'unsat' and k1_reforcada['passo'] == 'unsat' else '❌'} |")
    mo.md("""
    | $N$ | regeneração | `e_invariante(Inv)` | $k=1$ com $\\neg\\mathsf E$ | $k=1$ com $\\neg\\mathsf E\\land\\mathrm{Inv}$ |
    |---|---|---|---|---|
    """ + "\n".join(linhas_a_mao) + """

    Sem regeneração, $\\mathrm{Inv}$ é indutivo e a $k$-indução reforçada fecha com $k=1$ até $N=6$, a custo
    desprezável. Com regeneração falha precisamente a indução.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Conclusões

    - O SFOTS `anel(N, regenera)` foi validado contra regras em Python em todos os estados ($N=2,3$).
    - A $k$-indução com $\neg\mathsf E$ falha no passo indutivo (contra-exemplos com dois testemunhos, inacessíveis);
      só fecha com $N=2$ a partir de $k=5$. Com $\sum t_i=1\land\bigwedge(c_i\to t_i)$ fecha com $k=1$.
    - PDR, interpolantes e Spacer concordam entre si e com a BFS; os invariantes passam em `e_invariante`. O PDR
      didático é o mais lento ($N=3$ já demora dezenas de segundos) e o Spacer direto o mais rápido. Em testes
      preliminares com $N=4,5$ o Spacer respondeu `unknown` na rotina do majorante do `itp_mc`. Por isso o limite
      razoável da comparação é $N=3$.
    - A regeneração torna o sistema inseguro: os três algoritmos detetam-no e o BMC dá o traço de 5 passos.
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
    -    [ChatGPT](https://chatgpt.com/share/6b0eecc8-673c-83eb-9d85-0a494bff94f2), 
    """)
    return

if __name__ == "__main__":
    app.run()