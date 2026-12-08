import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")


@app.cell
def _():
    import math
    import time

    import marimo as mo
    import z3

    return math, mo, time, z3


@app.cell
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2: Raiz quadrada inteira

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    Variáveis sem sinal de $w$ bits ($w$ par), $M = 2^w-1$. O estado de erro é o *overflow* de $s+t$
    ($s+t>M$, com o valor de $t$ já atualizado). Propriedades: correção parcial, segurança e terminação.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 1. Matemática do programa

    **Invariante.** Depois de $k$ iterações: $r=k$, $t=2k+1$, $s=(k+1)^2$.
    Passo: $t'=2k+3$ e $s'=(k+1)^2+2k+3=(k+2)^2$.
    À saída do ciclo $s=(r+1)^2>n$ e $r^2$ é o valor anterior de $s$, logo $r^2\le n$: vale a pós-condição.

    **$B_{\max}$.** A iteração $j$ só corre se $j^2\le n$ e calcula $s'=(j+1)^2$. Há erro nessa iteração sse
    $(j+1)^2>2^w-1$. Com $w=2q$, isso acontece sse $j\ge 2^q-1$. O menor $n$ com erro é $(2^q-1)^2$, logo
    $$B_{\max}(w)=\big(2^{w/2}-1\big)^2 .$$
    Com $B_{\max}$ não há erro; com $B_{\max}+1$ o input $n=B_{\max}$ é permitido e dá erro.
    Para qualquer máximo $M$ a fórmula generaliza-se para $\lfloor\sqrt M\rfloor^2$.

    **Outras operações.** Nos estados acessíveis $r<t\le s\le n$. Logo `r+1` e `t+2` não dão a volta;
    se $t+2>M$ então $s+t>M$ e o erro é detetado primeiro.
    """)
    return


@app.cell
def _(math):
    def B_max(w, M=None):
        """Maior B seguro: (2^(w/2) - 1)^2 para w bits sem sinal, ou isqrt(M)^2 para um máximo M qualquer."""
        if M is None:
            return (2 ** (w // 2) - 1) ** 2
        return math.isqrt(M) ** 2

    def simula(n, M):
        """Executa o programa em Python. Devolve (r, houve_overflow)."""
        r, s, t = 0, 1, 1
        while s <= n:
            novo_t = t + 2
            if s + novo_t > M:
                return None, True
            r, t = r + 1, novo_t
            s += t
        return r, False

    return B_max, simula


@app.cell
def _():
    def tabela_md(cabecalho, linhas):
        """Tabela em markdown."""
        topo = ["| " + " | ".join(cabecalho) + " |", "|" + "---|" * len(cabecalho)]
        return "\n".join(topo + ["| " + " | ".join(map(str, linha)) + " |" for linha in linhas])

    return (tabela_md,)


@app.cell
def _(B_max, math, mo, simula, tabela_md):
    linhas_simulacao = []
    for largura in range(2, 13, 2):
        maximo = 2**largura - 1
        primeiro_overflow, correto = None, True
        for entrada in range(2**largura):
            resultado, overflow = simula(entrada, maximo)
            if overflow and primeiro_overflow is None:
                primeiro_overflow = entrada
            if primeiro_overflow is None:
                correto = correto and resultado == math.isqrt(entrada)
            else:
                correto = correto and overflow
        correto = correto and primeiro_overflow == B_max(largura)
        assert correto
        linhas_simulacao.append((largura, maximo, B_max(largura), primeiro_overflow, "✅"))
    mo.md(r"""
    Execução direta para todos os $0\le n<2^w$: sem *overflow*, `r == math.isqrt(n)`; o menor $n$ com *overflow*
    é `B_max(w)` e todos os seguintes também dão erro.

    """ + tabela_md(["w", "M", "B_max(w)", "menor n com overflow", "ok"], linhas_simulacao))
    return


@app.cell
def _(B_max, mo, tabela_md):
    def maximo_intermedio(n, M):
        """Maior valor calculado (r+1, t+2, s+t) até ao overflow ou ao fim; devolve (máximo, houve_overflow)."""
        r, s, t = 0, 1, 1
        maximo = max(n, 1)
        while s <= n:
            novo_t = t + 2
            maximo = max(maximo, r + 1, novo_t, s + novo_t)
            if novo_t > M:
                assert s + novo_t > M     # t+2 sozinho já dava volta: o teste s+t > M dispara primeiro
            if s + novo_t > M:
                return maximo, True
            r, t = r + 1, novo_t
            s += t
        return maximo, False

    linhas_bits = []
    for largura_bits in range(2, 13, 2):
        maximo_bits = 2**largura_bits - 1
        pior = max(maximo_intermedio(n, maximo_bits)[0] for n in range(B_max(largura_bits) + 1))
        assert pior < 2 ** (largura_bits + 2)
        linhas_bits.append((largura_bits, maximo_bits, pior, 2 ** (largura_bits + 2) - 1, "✅"))
    mo.md(r"""
    **Verificação de que $w+2$ bits chegam em `BitVec`** (para todo $0\le n\le B_{\max}$, que cobre $B_{\max}$ e
    $B_{\max}+1$): o maior valor intermédio calculado (`r+1`, `t+2`, `s+t`) cabe sempre em $w+2$ bits, e quando
    `t+2` já excede $M$ o teste $s+t>M$ dispara primeiro.

    """ + tabela_md(["w", "M", "maior valor intermédio", "máximo de w+2 bits", "cabe"], linhas_bits))
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 2. O CFA

    Locais: `system`, `do`, `upd_rt`, `upd_s`, `stop`, `error`. A guarda de *overflow* está no ramo
    `upd_rt → error` e usa o $t$ já atualizado; `s := s+t` está noutro local (`upd_s`) para a ordem das
    atribuições ficar explícita.

    | local | $\mathsf T_\ell$ | ramos |
    |---|---|---|
    | `system` | $0\le n'<B,\ r'=0,\ s'=1,\ t'=1$ | → `do` (True) |
    | `do` | identidade | → `upd_rt` ($s\le n$), → `stop` ($s>n$) |
    | `upd_rt` | $r'=r+1,\ t'=t+2$ | → `error` ($s+t>M$), → `upd_s` ($s+t\le M$) |
    | `upd_s` | $s'=s+t$ | → `do` (True) |
    | `stop`, `error` | identidade | terminais |

    ```mermaid
    flowchart LR
        system --> do
        do -->|"s ≤ n"| upd_rt
        do -->|"s > n"| stop
        upd_rt -->|"s+t ≤ M"| upd_s
        upd_rt -->|"s+t > M"| error
        upd_s --> do
    ```

    **Tipos.** `"int"`: inteiros matemáticos. `"bv"`: vetores de $w+2$ bits com o teste explícito $s+t>M$.
    Escolheram-se os bits extra em vez de `BVAddNoOverflow`: nos estados acessíveis $s,t\le M+2$, logo
    $s+t<2^{w+2}$ e nada dá a volta antes do teste. Na pós-condição, $r^2$ e $(r+1)^2$ calculam-se depois de
    `ZeroExt` para $2W+1$ bits ($W$ = largura das variáveis). Todas as comparações são sem sinal.

    **`wp`.** $\mathsf{wp}_\ell(Q)\equiv\forall\mathsf X'\cdot\mathsf T_\ell\to Q(\mathsf X')$: substituição para
    atribuições; em `system` um $\forall n'$.
    """)
    return


@app.cell
def _(z3):
    class CFA:
        """CFA parametrizado por w, B e tipo ("int" ou "bv"). Estado X = (n, r, s, t)."""

        def __init__(self, w, B, tipo="int", M=None):
            self.w, self.B, self.tipo = w, B, tipo
            self.M = 2**w - 1 if M is None else M
            self.locais = ["system", "do", "upd_rt", "upd_s", "stop", "error"]
            self.nomes = ["n", "r", "s", "t"]
            if tipo == "int":
                self.sort = self.sort_ranking = z3.IntSort()
                self.largura = None
                nova_variavel = z3.Int
            else:
                self.largura = w + 2
                self.sort = z3.BitVecSort(self.largura)
                self.sort_ranking = z3.BitVecSort(self.largura + 1)
                nova_variavel = lambda nome: z3.BitVec(nome, self.largura)
            self.X = [nova_variavel(nome) for nome in self.nomes]
            self.Xp = [nova_variavel(nome + "'") for nome in self.nomes]
            n, r, s, t = self.X
            self.atribuicoes = {"upd_rt": {"r": r + 1, "t": t + 2}, "upd_s": {"s": s + t}}

        def valor(self, numero):
            return z3.IntVal(numero) if self.tipo == "int" else z3.BitVecVal(numero, self.largura)

        def estende(self, expressao):
            """Largura extra para multiplicar sem wrap-around (nada a fazer em Int)."""
            if self.tipo == "int":
                return expressao
            if self.largura is None:
                raise ValueError("CFA não inicializado com tipo 'bv'")
            return z3.ZeroExt(self.largura + 1, expressao)

        def constante_estendida(self, numero):
            if self.tipo == "int":
                return z3.IntVal(numero)
            if self.largura is None:
                raise ValueError("CFA não inicializado com tipo 'bv'")
            return z3.BitVecVal(numero, 2 * self.largura + 1)

        def menor_igual(self, a, b):
            return a <= b if self.tipo == "int" else z3.ULE(a, b)

        def menor(self, a, b):
            return a < b if self.tipo == "int" else z3.ULT(a, b)

        def overflow(self, s, t):
            return self.menor(self.valor(self.M), s + t)

        def pos_condicao(self, estado):
            """r^2 <= n < (r+1)^2."""
            n, r, s, t = [self.estende(variavel) for variavel in estado]
            return z3.And(self.menor_igual(r * r, n), self.menor(n, (r + 1) * (r + 1)))

        def ranking(self, estado):
            """rho = n - s, como inteiro com sinal (um bit extra em BitVec)."""
            n, r, s, t = estado
            if self.tipo == "int":
                return n - s
            return z3.ZeroExt(1, n) - z3.ZeroExt(1, s)

        def n_valido(self, n):
            """Condição assume 0 <= n < B."""
            if self.tipo == "int":
                return z3.And(n >= 0, n < self.B)
            return self.menor(n, self.valor(self.B))

        def T(self, local):
            """Relação de transição T_local(X, X')."""
            if local == "system":
                return z3.And(self.n_valido(self.Xp[0]), self.Xp[1] == 0, self.Xp[2] == 1, self.Xp[3] == 1)
            atribuicoes = self.atribuicoes.get(local, {})
            return z3.And([self.Xp[i] == atribuicoes.get(nome, self.X[i]) for i, nome in enumerate(self.nomes)])

        def ramos(self):
            """(origem, destino) -> guarda sw (função de um estado)."""
            return {("system", "do"): lambda estado: z3.BoolVal(True),
                    ("do", "upd_rt"): lambda estado: self.menor_igual(estado[2], estado[0]),
                    ("do", "stop"): lambda estado: self.menor(estado[0], estado[2]),
                    ("upd_rt", "error"): lambda estado: self.overflow(estado[2], estado[3]),
                    ("upd_rt", "upd_s"): lambda estado: z3.Not(self.overflow(estado[2], estado[3])),
                    ("upd_s", "do"): lambda estado: z3.BoolVal(True)}

        def wp(self, local, Q):
            """Weakest pre-condition de Q (fórmula sobre X) no local indicado."""
            if local == "system":
                n_novo = z3.Int("n_novo") if self.tipo == "int" else z3.BitVec("n_novo", self.largura)
                Q_depois = z3.substitute(Q, (self.X[0], n_novo), (self.X[1], self.valor(0)),
                                         (self.X[2], self.valor(1)), (self.X[3], self.valor(1)))
                return z3.ForAll([n_novo], z3.Implies(self.n_valido(n_novo), Q_depois))
            atribuicoes = self.atribuicoes.get(local, {})
            return z3.substitute(Q, *[(self.X[i], atribuicoes[nome])
                                      for i, nome in enumerate(self.nomes) if nome in atribuicoes])

    return (CFA,)


@app.cell
def _(z3):
    def avalia(cfa, formula, atual, seguinte=None):
        """Valor de uma fórmula em estados concretos (tuplos de inteiros)."""
        substituicoes = list(zip(cfa.X, [cfa.valor(v) for v in atual]))
        if seguinte is not None:
            substituicoes += list(zip(cfa.Xp, [cfa.valor(v) for v in seguinte]))
        return z3.is_true(z3.simplify(z3.substitute(formula, *substituicoes)))

    def executa(cfa, n):
        """Percorre o CFA para o input n. Devolve o traço [(local, estado à entrada do local)]."""
        traco, local, estado = [("system", (0, 0, 0, 0))], "system", (0, 0, 0, 0)
        while local not in ("stop", "error"):
            if local == "system":
                seguinte = (n, 0, 1, 1)
            else:
                atribuicoes = cfa.atribuicoes.get(local, {})
                seguinte = tuple(
                    z3.simplify(z3.substitute(atribuicoes.get(nome, cfa.X[i]),
                                              *zip(cfa.X, [cfa.valor(v) for v in estado]))).as_long()
                    for i, nome in enumerate(cfa.nomes))
            destino = next(d for (o, d), guarda in cfa.ramos().items()
                           if o == local and avalia(cfa, guarda(cfa.X), seguinte))
            local, estado = destino, seguinte
            traco.append((local, estado))
        return traco

    def valida_traco(cfa, traco):
        """O traço começa em system, respeita as transições e as guardas, e termina em error."""
        valido = traco[0][0] == "system" and traco[-1][0] == "error"
        for (origem, atual), (destino, seguinte) in zip(traco, traco[1:]):
            if not valido:
                break
            guarda = cfa.ramos().get((origem, destino))
            valido = valido and guarda is not None
            valido = valido and avalia(cfa, cfa.T(origem), atual, seguinte)
            if guarda is not None:
                valido = valido and avalia(cfa, guarda(cfa.X), seguinte)
        return bool(valido)

    return avalia, executa, valida_traco


@app.cell
def _(B_max, CFA, executa, mo, simula, tabela_md, z3):
    linhas_validacao = []
    for largura_teste in (2, 4, 6):
        for tipo_teste in ("int", "bv"):
            cfa_teste = CFA(largura_teste, 2**largura_teste, tipo_teste)
            igual = True
            for entrada_teste in range(2**largura_teste):
                local_final, estado_final = executa(cfa_teste, entrada_teste)[-1]
                resultado_teste, overflow_teste = simula(entrada_teste, cfa_teste.M)
                igual = igual and (local_final == "error") == overflow_teste
                igual = igual and (overflow_teste or estado_final[1] == resultado_teste)
            assert igual
            linhas_validacao.append((largura_teste, tipo_teste, "✅"))

    cfa_wp = CFA(4, B_max(4), "bv")
    n_wp, r_wp, s_wp, t_wp = cfa_wp.X
    pos_wp = z3.And(z3.ULE(s_wp, t_wp), z3.ULT(r_wp, cfa_wp.valor(7)))
    wp_correto = {}
    for local_wp in cfa_wp.locais:
        pos_depois = z3.substitute(pos_wp, *zip(cfa_wp.X, cfa_wp.Xp))
        definicao = z3.ForAll(cfa_wp.Xp, z3.Implies(cfa_wp.T(local_wp), pos_depois))
        solver_wp = z3.Solver()
        solver_wp.add(z3.Not(definicao == cfa_wp.wp(local_wp, pos_wp)))
        wp_correto[local_wp] = solver_wp.check() == z3.unsat
    assert all(wp_correto.values())
    mo.md(r"""
    **Teste do CFA:** para todos os $n<2^w$ o local final e o valor de `r` obtidos a percorrer o CFA coincidem
    com o programa em Python.

    """ + tabela_md(["w", "tipo", "coincide"], linhas_validacao) + r"""

    **Teste de `wp`** ($w=4$, `bv`, $Q\equiv s\le t\land r<7$): `wp` é equivalente a $\forall\mathsf X'\cdot\mathsf T_\ell\to Q'$
    em todos os locais: """ + ", ".join(f"`{local}` ✅" for local in wp_correto) + ".")
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 3. Os dois sistemas de CHCs

    $\mathsf{sw}_{\ell,\ell'}$ é a guarda do ramo. Com $\varphi\equiv r^2\le n<(r+1)^2$:

    **Pré-condições** ($P_\ell$: estado à entrada de $\ell$; guarda avaliada em $\mathsf X'$):
    $$P_{\mathsf{system}}(\mathsf X)\qquad
      P_\ell(\mathsf X)\land\mathsf T_\ell(\mathsf X,\mathsf X')\land\mathsf{sw}_{\ell,\ell'}(\mathsf X')\to P_{\ell'}(\mathsf X')$$
    $$P_{\mathsf{stop}}\land\neg\varphi\to\bot\qquad P_{\mathsf{error}}\to\bot$$

    **Pós-condições** ($Q_\ell$: estado à saída de $\ell$; guarda avaliada em $\mathsf X$):
    $$\mathsf T_{\mathsf{system}}(\mathsf X,\mathsf X')\to Q_{\mathsf{system}}(\mathsf X')\qquad
      Q_\ell(\mathsf X)\land\mathsf{sw}_{\ell,\ell'}(\mathsf X)\land\mathsf T_{\ell'}(\mathsf X,\mathsf X')\to Q_{\ell'}(\mathsf X')$$
    $$Q_{\mathsf{stop}}\land\neg\varphi\to\bot\qquad Q_{\mathsf{error}}\to\bot$$

    A cláusula do segundo sistema equivale a $Q_\ell\land\mathsf{sw}_{\ell,\ell'}\to\mathsf{wp}_{\ell'}(Q_{\ell'})$.
    `sat` (modelo) ⇒ `error` inacessível e pós-condição válida; `unsat` ⇒ há um traço do CFA até `error` ou
    a `stop` com $\neg\varphi$ (o contra-exemplo é dado pelo BMC do CFA, na §6).
    Um modelo do Spacer é validado substituindo os predicados em cada cláusula e verificando que é válida.
    """)
    return


@app.cell
def _(z3):
    class Sistema:
        """Sistema de CHCs: clausulas = [(nome, variáveis quantificadas, fórmula)]."""

        def __init__(self, nome, cfa, constroi, predicados=None, clausulas=None):
            self.nome, self.cfa, self.constroi = nome, cfa, constroi
            self.predicados = predicados or {}
            self.clausulas = clausulas or []

    def novos_predicados(cfa, prefixo):
        return {local: z3.Function(f"{prefixo}_{local}", *[cfa.sort] * 4, z3.BoolSort()) for local in cfa.locais}

    def clausulas_pre(cfa, P):
        X, Xp, falso = cfa.X, cfa.Xp, z3.BoolVal(False)
        clausulas = [("facto P_system", X, P["system"](*X))]
        for (origem, destino), guarda in cfa.ramos().items():
            corpo = z3.And(P[origem](*X), cfa.T(origem), guarda(Xp))
            clausulas.append((f"{origem}→{destino}", X + Xp, z3.Implies(corpo, P[destino](*Xp))))
        clausulas.append(("pós-condição", X, z3.Implies(z3.And(P["stop"](*X), z3.Not(cfa.pos_condicao(X))), falso)))
        clausulas.append(("error inacessível", X, z3.Implies(P["error"](*X), falso)))
        return clausulas

    def clausulas_pos(cfa, Q):
        X, Xp, falso = cfa.X, cfa.Xp, z3.BoolVal(False)
        clausulas = [("facto Q_system", X + Xp, z3.Implies(cfa.T("system"), Q["system"](*Xp)))]
        for (origem, destino), guarda in cfa.ramos().items():
            corpo = z3.And(Q[origem](*X), guarda(X), cfa.T(destino))
            clausulas.append((f"{origem}→{destino}", X + Xp, z3.Implies(corpo, Q[destino](*Xp))))
        clausulas.append(("pós-condição", X, z3.Implies(z3.And(Q["stop"](*X), z3.Not(cfa.pos_condicao(X))), falso)))
        clausulas.append(("error inacessível", X, z3.Implies(Q["error"](*X), falso)))
        return clausulas

    def chcs_pre(cfa):
        """Sistema de CHCs orientado às pré-condições (um predicado P_l por local)."""
        predicados = novos_predicados(cfa, "P")
        return Sistema("pré (P)", cfa, lambda P: clausulas_pre(cfa, P), predicados, clausulas_pre(cfa, predicados))

    def chcs_pos(cfa):
        """Sistema de CHCs orientado às pós-condições (um predicado Q_l por local)."""
        predicados = novos_predicados(cfa, "Q")
        return Sistema("pós (Q)", cfa, lambda Q: clausulas_pos(cfa, Q), predicados, clausulas_pos(cfa, predicados))

    return Sistema, chcs_pos, chcs_pre, novos_predicados


@app.cell
def _(time, z3):
    def tem_quantificador(formula):
        return z3.is_quantifier(formula) or (z3.is_app(formula) and any(tem_quantificador(f) for f in formula.children()))

    def elimina_quantificadores(formula):
        """Elimina os quantificadores que o Spacer deixa nos modelos e simplifica."""
        if not tem_quantificador(formula):
            return z3.simplify(formula)
        objetivo = z3.Goal()
        objetivo.add(formula)
        tatica = z3.TryFor(z3.Then("qe", "ctx-solver-simplify"), 10_000)
        return z3.simplify(z3.Or([z3.And(*sub) for sub in tatica(objetivo)]))

    def spacer(sistema, timeout=10_000):
        """Resolve o sistema com o Spacer. Devolve dict(res, modelo, tempo, motivo)."""
        solver = z3.SolverFor("HORN")
        solver.set("timeout", timeout)
        solver.add([z3.ForAll(variaveis, formula) if variaveis else formula
                    for _, variaveis, formula in sistema.clausulas])
        inicio = time.time()
        resultado = solver.check()
        saida = {"res": str(resultado), "tempo": time.time() - inicio, "modelo": None, "motivo": ""}
        if resultado == z3.sat:
            modelo = solver.model()
            saida["modelo"] = {local: elimina_quantificadores(modelo.eval(predicado(*sistema.cfa.X)))
                               for local, predicado in sistema.predicados.items()}
        elif resultado == z3.unknown:
            saida["motivo"] = solver.reason_unknown()
        return saida

    def valida_modelo(sistema, modelo):
        """Cada cláusula, com os predicados trocados pelo modelo, é válida? Devolve os nomes das que falham."""
        X = sistema.cfa.X
        predicados = {local: (f if callable(f) else (lambda *args, _f=f: z3.substitute(_f, *zip(X, args))))
                      for local, f in modelo.items()}
        falhas = []
        for nome, _, formula in sistema.constroi(predicados):
            solver = z3.Solver()
            solver.set("timeout", 20_000)
            solver.add(z3.Not(formula))
            if solver.check() != z3.unsat:
                falhas.append(nome)
        return falhas

    return spacer, valida_modelo


@app.cell
def _(mo):
    mo.md(r"""
    ## 4. Spacer com `BitVec` e com `Int`

    Para cada configuração resolvem-se os dois sistemas com $B=B_{\max}$ (esperado `sat`) e com
    $B=B_{\max}+1$ (esperado `unsat`). Os modelos `sat` são revalidados cláusula a cláusula.
    """)
    return


@app.cell
def _(B_max, CFA, chcs_pos, chcs_pre, mo, spacer, tabela_md, valida_modelo):
    TIMEOUT_MS = 5_000
    configuracoes = [("bv", 2), ("bv", 4), ("bv", 6), ("bv", 8),
                     ("int", 2), ("int", 4), ("int", 6), ("int", 8), ("int", 10)]
    linhas_spacer, respondeu_spacer, modelos_spacer = [], {}, {}
    for tipo_spacer, largura_spacer in configuracoes:
        for extra in (0, 1):
            cfa_spacer = CFA(largura_spacer, B_max(largura_spacer) + extra, tipo_spacer)
            for construir_sistema in (chcs_pre, chcs_pos):
                sistema = construir_sistema(cfa_spacer)
                resposta = spacer(sistema, TIMEOUT_MS)
                esperado = "sat" if extra == 0 else "unsat"
                nota = resposta["motivo"]
                if resposta["res"] == "sat":
                    assert not valida_modelo(sistema, resposta["modelo"])
                    nota = "modelo válido ✅"
                    if tipo_spacer == "bv" and largura_spacer in (2, 4):
                        modelos_spacer[f"{tipo_spacer} w={largura_spacer}, B_max, {sistema.nome}"] = resposta["modelo"]
                if resposta["res"] != "unknown":
                    assert resposta["res"] == esperado, (tipo_spacer, largura_spacer, extra, sistema.nome)
                respondeu_spacer.setdefault((tipo_spacer, largura_spacer), []).append(resposta["res"] != "unknown")
                linhas_spacer.append((tipo_spacer, largura_spacer, "B_max" + ("+1" if extra else ""), sistema.nome,
                                      resposta["res"], esperado, f"{resposta['tempo']:.2f}", nota))

    partes_resumo = []
    for tipo_resumo, nome_resumo in (("bv", "BitVec"), ("int", "Int")):
        larguras = [w for t, w in configuracoes if t == tipo_resumo]
        responderam = [w for w in larguras if all(respondeu_spacer[(tipo_resumo, w)])]
        falharam = [w for w in larguras if not all(respondeu_spacer[(tipo_resumo, w)])]
        partes_resumo.append(f"`{nome_resumo}` respondeu (`sat`/`unsat`) até $w={max(responderam, default=0)}$"
                             + (f" e deu `unknown` a partir de $w={min(falharam)}$" if falharam else ""))
    resumo_spacer = (f"Medido com limite de {TIMEOUT_MS // 1000} s por consulta, em todas as linhas da tabela: "
                     + "; ".join(partes_resumo) + ".")
    em_bloco = lambda texto: mo.md("```\n" + texto + "\n```")
    mo.vstack([
        mo.md(tabela_md(["tipo", "w", "B", "sistema", "resultado", "esperado", "tempo (s)", "nota"], linhas_spacer)
              + "\n\n- " + resumo_spacer + r"""
    - Sempre que o Spacer responde, a resposta é a esperada (`sat` com $B_{\max}$, `unsat` com $B_{\max}+1$) e os
      modelos `sat` são válidos cláusula a cláusula. O `unknown` é um limite de tempo e não diz nada sobre a
      segurança do programa.
    - As fórmulas não-lineares não foram aproximadas. Onde o Spacer não responde, a segurança prova-se com
      invariantes escritos à mão e verificados (§5).
    - Os modelos devolvidos (uma asserção por local) para `BitVec` com $w=2,4$ estão nos painéis abaixo."""),
        mo.accordion({nome: em_bloco("\n".join(f"{local}: {formula}" for local, formula in modelo.items()))
                      for nome, modelo in modelos_spacer.items()}),
    ])
    return (resumo_spacer,)


@app.cell
def _(mo):
    mo.md(r"""
    ## 5. Modelos escritos à mão

    Com $c=2^{w/2}-1$ e $B=c^2$, o invariante do ciclo (§1) é
    $$I_{do}\equiv 0\le n<B\land r\ge0\land s=(r+1)^2\land t=2r+1\land r^2\le n .$$

    | local | $P_\ell$ (entrada) | $Q_\ell$ (saída) |
    |---|---|---|
    | `system` | True | $0\le n<B\land r=0\land s=1\land t=1$ |
    | `do` | $I_{do}$ | $I_{do}$ |
    | `upd_rt` | $I_{do}\land s\le n$ | $0\le n<B\land s=r^2\land t=2r+1\land r\ge1\land r^2\le n$ |
    | `upd_s` | $0\le n<B\land s=r^2\land t=2r+1\land r\ge1\land r^2\le n\land s+t\le M$ | $I_{do}\land r\ge1\land s\le M$ |
    | `stop` | $I_{do}\land s>n$ | $I_{do}\land s>n$ |
    | `error` | False | False |

    `error` pode ser `False` porque $(r+1)^2\le n<c^2\Rightarrow r+2\le c\Rightarrow(r+2)^2\le c^2\le M$:
    é aqui que $B\le B_{\max}$ é usado. Com $B_{\max}+1$ falha exatamente a cláusula `upd_rt→error`.
    Em `stop`, $I_{do}\land s>n$ dá $r^2\le n<(r+1)^2$.
    """)
    return


@app.cell
def _(z3):
    def invariante_ciclo(cfa, estado):
        """I_do: invariante de acessibilidade no local do ciclo."""
        n, r, s, t = [cfa.estende(variavel) for variavel in estado]
        c = cfa.constante_estendida
        positivos = [n >= 0, r >= 0] if cfa.tipo == "int" else []
        return z3.And(*positivos, cfa.menor(n, c(cfa.B)), s == (r + 1) * (r + 1), t == 2 * r + 1,
                      cfa.menor_igual(r * r, n))

    def invariantes_pre(cfa):
        """Predicados P_l à mão (funções do estado)."""
        c = cfa.constante_estendida

        def predicado(local):
            def invariante(*estado):
                n, r, s, t = [cfa.estende(variavel) for variavel in estado]
                positivos = [n >= 0] if cfa.tipo == "int" else []
                if local == "system":
                    return z3.BoolVal(True)
                if local == "do":
                    return invariante_ciclo(cfa, estado)
                if local == "upd_rt":
                    return z3.And(invariante_ciclo(cfa, estado), cfa.menor_igual(s, n))
                if local == "upd_s":
                    return z3.And(*positivos, cfa.menor(n, c(cfa.B)), s == r * r, t == 2 * r + 1,
                                  cfa.menor_igual(c(1), r), cfa.menor_igual(r * r, n),
                                  cfa.menor_igual(s + t, c(cfa.M)))
                if local == "stop":
                    return z3.And(invariante_ciclo(cfa, estado), cfa.menor(n, s))
                return z3.BoolVal(False)
            return invariante
        return {local: predicado(local) for local in cfa.locais}

    def invariantes_pos(cfa):
        """Predicados Q_l à mão (funções do estado)."""
        c = cfa.constante_estendida

        def predicado(local):
            def invariante(*estado):
                n, r, s, t = [cfa.estende(variavel) for variavel in estado]
                positivos = [n >= 0] if cfa.tipo == "int" else []
                if local == "system":
                    return z3.And(*positivos, cfa.menor(n, c(cfa.B)), r == 0, s == 1, t == 1)
                if local == "do":
                    return invariante_ciclo(cfa, estado)
                if local == "upd_rt":
                    return z3.And(*positivos, cfa.menor(n, c(cfa.B)), s == r * r, t == 2 * r + 1,
                                  cfa.menor_igual(c(1), r), cfa.menor_igual(r * r, n))
                if local == "upd_s":
                    return z3.And(invariante_ciclo(cfa, estado), cfa.menor_igual(c(1), r), cfa.menor_igual(s, c(cfa.M)))
                if local == "stop":
                    return z3.And(invariante_ciclo(cfa, estado), cfa.menor(n, s))
                return z3.BoolVal(False)
            return invariante
        return {local: predicado(local) for local in cfa.locais}

    return invariante_ciclo, invariantes_pos, invariantes_pre


@app.cell
def _(B_max, CFA, chcs_pos, chcs_pre, invariantes_pos, invariantes_pre, mo, tabela_md, time, valida_modelo):
    linhas_maos, tempos_maos = [], []
    for tipo_maos, larguras_maos in (("bv", (2, 4, 6, 8, 12, 16)), ("int", (2, 4, 8, 16, 32, 64))):
        for largura_maos in larguras_maos:
            for extra_maos in (0, 1):
                inicio_maos = time.time()
                cfa_maos = CFA(largura_maos, B_max(largura_maos) + extra_maos, tipo_maos)
                celulas = []
                for construir_modelo, invariantes in ((chcs_pre, invariantes_pre), (chcs_pos, invariantes_pos)):
                    falhas = valida_modelo(construir_modelo(cfa_maos), invariantes(cfa_maos))
                    assert falhas == ([] if extra_maos == 0 else ["upd_rt→error"])
                    celulas.append("✅ modelo" if not falhas else "❌ " + ", ".join(falhas))
                tempos_maos.append(time.time() - inicio_maos)
                linhas_maos.append((tipo_maos, largura_maos, "B_max" + ("+1" if extra_maos else ""), *celulas,
                                    f"{tempos_maos[-1]:.2f}"))
    mo.md(tabela_md(["tipo", "w", "B", "pré (P)", "pós (Q)", "tempo (s)"], linhas_maos) + r"""

    Com $B_{\max}$ os dois sistemas têm modelo, o que prova a segurança e a correção parcial
    (`Int` até $w=64$, `BitVec` até $w=16$). Com $B_{\max}+1$ só falha o ramo `upd_rt→error`.
    """ + f"""
    Cada linha (construir os dois sistemas e validar as suas cláusulas) demorou no máximo {max(tempos_maos):.2f} s.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 6. O maior $B$ seguro

    - **Segurança com $B=B_{\max}(w)$:** o sistema de CHCs tem modelo (Spacer para `BitVec` $w=2,4$; modelos à mão
      para os restantes $w$, §5).
    - **Insegurança com $B_{\max}+1$:** um traço do CFA até `error` mostra que não há modelo (um modelo teria de
      conter o estado final em $P_{\mathsf{error}}$, que é `False`). O traço é encontrado por BMC sobre o CFA e
      revalidado com `valida_traco`.
    """)
    return


@app.cell
def _(z3):
    def bmc_cfa(cfa, passos_maximos):
        """Traço mais curto de system até error, com [(local, estado)], ou None."""
        ids = {local: indice for indice, local in enumerate(cfa.locais)}
        nova = z3.Int if cfa.tipo == "int" else (lambda nome: z3.BitVec(nome, cfa.largura))
        estado_em = lambda passo: [nova(f"{nome}@{passo}") for nome in cfa.nomes]
        local_em = lambda passo: z3.Int(f"local@{passo}")
        estados = [estado_em(0)]
        solver = z3.Solver()
        solver.add(local_em(0) == ids["system"])
        for passo in range(1, passos_maximos + 1):
            estados.append(estado_em(passo))
            opcoes = []
            for (origem, destino), guarda in cfa.ramos().items():
                transicao = z3.substitute(cfa.T(origem), *zip(cfa.X, estados[passo - 1]), *zip(cfa.Xp, estados[passo]))
                guarda_depois = z3.substitute(guarda(cfa.X), *zip(cfa.X, estados[passo]))
                opcoes.append(z3.And(local_em(passo - 1) == ids[origem], local_em(passo) == ids[destino],
                                     transicao, guarda_depois))
            solver.add(z3.Or(opcoes))
            solver.push()
            solver.add(local_em(passo) == ids["error"])
            if solver.check() == z3.sat:
                modelo = solver.model()
                return [(cfa.locais[modelo.eval(local_em(p), model_completion=True).as_long()],
                         tuple(modelo.eval(v, model_completion=True).as_long() for v in estados[p]))
                        for p in range(passo + 1)]
            solver.pop()
        return None

    return (bmc_cfa,)


@app.cell
def _(B_max, CFA, bmc_cfa, mo, tabela_md, valida_traco):
    linhas_tracos, traco_exemplo = [], None
    for tipo_traco, larguras_traco in (("bv", (2, 4, 6)), ("int", (2, 4, 6, 8, 10))):
        for largura_traco in larguras_traco:
            cfa_traco = CFA(largura_traco, B_max(largura_traco) + 1, tipo_traco)
            traco = bmc_cfa(cfa_traco, 3 * 2 ** (largura_traco // 2) + 4)
            entrada_com_erro = traco[1][1][0]
            assert valida_traco(cfa_traco, traco) and entrada_com_erro == B_max(largura_traco)
            linhas_tracos.append((tipo_traco, largura_traco, B_max(largura_traco) + 1, len(traco) - 1, entrada_com_erro, "✅"))
            if (tipo_traco, largura_traco) == ("bv", 4):
                traco_exemplo = traco
    assert traco_exemplo is not None
    _, (_, _, s_erro, t_erro) = traco_exemplo[-2]     # estado à entrada de upd_rt, antes do erro
    M_exemplo = 2**4 - 1
    assert s_erro + t_erro + 2 > M_exemplo and traco_exemplo[-1][0] == "error"
    mo.md(tabela_md(["tipo", "w", "B", "passos", "n", "traço válido"], linhas_tracos) + r"""

    O input que dá erro é sempre $n=B_{\max}(w)$. Para $w=4$ (`bv`), $B=10$, com o estado $(n,r,s,t)$ à entrada
    de cada local:

    """ + tabela_md(["passo", "local", "(n, r, s, t)"],
                    [(i, f"`{local}`", estado) for i, (local, estado) in enumerate(traco_exemplo)]) + """

    """ + f"""Em `upd_rt` com $s={s_erro},\\ t={t_erro}$: $t'={t_erro + 2}$ e $s+t'={s_erro + t_erro + 2}>M={M_exemplo}$, logo `error`.
    """)
    return


@app.cell
def _(B_max, mo, simula, tabela_md):
    linhas_execucao = []
    for largura_exec in (12, 16, 32):
        maximo_exec = 2**largura_exec - 1
        assert simula(B_max(largura_exec), maximo_exec)[1]
        assert not simula(B_max(largura_exec) - 1, maximo_exec)[1]
        linhas_execucao.append((largura_exec, B_max(largura_exec), "✅", "✅"))
    mo.md(r"""
    Para $w=12,16,32$ confirma-se por execução direta (para $w=64$ vale a fórmula da §1, pois seriam $2^{32}$ iterações):

    """ + tabela_md(["w", "B_max(w)", "n = B_max dá erro", "n = B_max − 1 não dá"], linhas_execucao))
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 7. Terminação

    **Ranking:** $\rho(\mathsf X)=n-s$. Em todo o estado acessível de `do` com $s\le n$ e para o estado $\mathsf X'$
    à volta de uma iteração sem erro:
    $$\rho(\mathsf X)\ge0,\qquad\rho(\mathsf X')<\rho(\mathsf X).$$
    Uma execução infinita passaria infinitas vezes por `do` com $s\le n$, e os valores de $\rho$ seriam uma
    sequência estritamente decrescente de inteiros $\ge0$, o que não existe. Aqui $\rho\ge0$ porque $s\le n$, e
    $\rho(\mathsf X')=n-s-t'$ com $t'=t+2\ge3$. Só é preciso o invariante linear $t\ge1$.

    **CHCs** com um predicado auxiliar $R_\ell(\mathsf X,\rho_0)$ que guarda $\rho$ à entrada da iteração
    ($P_{do}$ é o invariante da §5, ou fica por descobrir):
    $$\begin{aligned}
    &P_{do}\land s\le n\to R_{\mathsf{rt}}(\mathsf X,\rho(\mathsf X)) &&
    P_{do}\land s\le n\land\rho<0\to\bot\\
    &R_{\mathsf{rt}}(\mathsf X,\rho_0)\land\mathsf T_{\mathsf{upd\_rt}}\land\mathsf{sw}_{\mathsf{rt},\mathsf{upd\_s}}(\mathsf X')\to R_{\mathsf s}(\mathsf X',\rho_0) &&
    R_{\mathsf s}(\mathsf X,\rho_0)\land\mathsf T_{\mathsf{upd\_s}}\to R_{\mathsf{do}}(\mathsf X',\rho_0)\\
    &R_{\mathsf{do}}(\mathsf X,\rho_0)\land\neg(\rho(\mathsf X)<\rho_0)\to\bot
    \end{aligned}$$
    Um modelo prova a terminação, para qualquer $B$ (as execuções com erro acabam em `error`).
    """)
    return


@app.cell
def _(Sistema, novos_predicados, z3):
    def chcs_termina(cfa, invariantes=None):
        """CHCs da função de ranking. Sem `invariantes`, os P_l dos locais do ciclo ficam como incógnitas."""
        X, Xp, falso = cfa.X, cfa.Xp, z3.BoolVal(False)
        ciclo = ("system", "do", "upd_rt", "upd_s")
        rho_antigo = z3.Const("rho_antigo", cfa.sort_ranking)
        P = invariantes or novos_predicados(cfa, "P")
        R = {nome: z3.Function(f"R_{nome}", *[cfa.sort] * 4, cfa.sort_ranking, z3.BoolSort())
             for nome in ("rt", "s", "do")}
        guarda_ciclo = cfa.ramos()[("do", "upd_rt")](X)
        sem_overflow = cfa.ramos()[("upd_rt", "upd_s")](Xp)

        clausulas = [("facto P_system", X, P["system"](*X))]
        for (origem, destino), guarda in cfa.ramos().items():
            if origem in ciclo and destino in ciclo:
                corpo = z3.And(P[origem](*X), cfa.T(origem), guarda(Xp))
                clausulas.append((f"P {origem}→{destino}", X + Xp, z3.Implies(corpo, P[destino](*Xp))))
        clausulas += [
            ("ρ ≥ 0", X, z3.Implies(z3.And(P["do"](*X), guarda_ciclo, cfa.ranking(X) < 0), falso)),
            ("guarda ρ", X, z3.Implies(z3.And(P["do"](*X), guarda_ciclo), R["rt"](*X, cfa.ranking(X)))),
            ("R upd_rt", X + Xp + [rho_antigo],
             z3.Implies(z3.And(R["rt"](*X, rho_antigo), cfa.T("upd_rt"), sem_overflow), R["s"](*Xp, rho_antigo))),
            ("R upd_s", X + Xp + [rho_antigo],
             z3.Implies(z3.And(R["s"](*X, rho_antigo), cfa.T("upd_s")), R["do"](*Xp, rho_antigo))),
            ("ρ decresce", X + [rho_antigo],
             z3.Implies(z3.And(R["do"](*X, rho_antigo), z3.Not(cfa.ranking(X) < rho_antigo)), falso)),
        ]
        predicados = {} if invariantes else P
        return Sistema("terminação", cfa, None, predicados, clausulas)

    return (chcs_termina,)


@app.cell
def _(B_max, CFA, chcs_termina, invariantes_pre, mo, spacer, tabela_md):
    linhas_termina = []
    for tipo_termina, largura_termina in (("int", 4), ("int", 8), ("int", 32), ("bv", 2), ("bv", 4)):
        for extra_termina in (0, 1):
            cfa_termina = CFA(largura_termina, B_max(largura_termina) + extra_termina, tipo_termina)
            for descricao, dado in (("invariante da §5", invariantes_pre(cfa_termina)), ("P por descobrir", None)):
                resposta_termina = spacer(chcs_termina(cfa_termina, dado), 5_000)
                linhas_termina.append((tipo_termina, largura_termina, "B_max" + ("+1" if extra_termina else ""),
                                       descricao, resposta_termina["res"], f"{resposta_termina['tempo']:.2f}"))
    sem_sat = [f"`{l[0]}` $w={l[1]}$, {l[2]}, {l[3]}: {l[4]}" for l in linhas_termina if l[4] != "sat"]
    mo.md(tabela_md(["tipo", "w", "B", "invariante P", "resultado", "tempo (s)"], linhas_termina) + r"""

    `sat` significa que $\rho=n-s$ é um ranking válido: o ciclo termina, também com $B_{\max}+1$. """
          + ("Casos sem `sat` (limitação do *solver*, não uma prova de não terminação): " + "; ".join(sem_sat) + "."
             if sem_sat else "Todos os casos deram `sat`."))
    return


@app.cell
def _(B_max, math, mo):
    ranking_valido = True
    for largura_rank in (2, 4, 6, 8, 10, 12):
        for entrada_rank in range(B_max(largura_rank)):
            s_rank, t_rank, r_rank = 1, 1, 0
            while s_rank <= entrada_rank:
                rho_antes = entrada_rank - s_rank
                t_rank += 2
                s_rank += t_rank
                r_rank += 1
                ranking_valido = ranking_valido and rho_antes >= 0 and entrada_rank - s_rank < rho_antes
            ranking_valido = ranking_valido and r_rank == math.isqrt(entrada_rank)
    assert ranking_valido
    mo.md(r"""
    Confirmação por execução ($w\le12$, todo $n<B_{\max}$): $\rho\ge0$ e estritamente decrescente em todas as
    iterações, e `r == isqrt(n)`. Segurança (§5–6) e terminação juntas garantem que, com $B_{\max}$, toda a execução
    chega a `stop` com $r^2\le n<(r+1)^2$.
    """)
    return


@app.cell
def _(mo, resumo_spacer):
    mo.md(r"""
    ## 8. Bónus

    **Escala.** A verificação dos modelos à mão (§5) funciona em `Int` com $w=32$ e $w=64$ em tempo desprezável:
    só se verificam cláusulas, não se procura o invariante. O Spacer não escala. """ + resumo_spacer + r"""
    A causa provável é a multiplicação em `BitVec` ($O(w^2)$ bits por iteração) e a não-linearidade em `Int`
    (hipótese, não medida).

    **Com sinal (complemento para dois).** O máximo passa a $M_s=2^{w-1}-1$ e $w$ já não tem de ser par. A dedução
    da §1 não usa a paridade, por isso $B_{\max}=\lfloor\sqrt{M_s}\rfloor^2$ (verificado abaixo; os inputs são $n\ge0$).
    """)
    return


@app.cell
def _(B_max, CFA, chcs_pos, chcs_pre, invariantes_pos, invariantes_pre, mo, simula, tabela_md, valida_modelo):
    linhas_sinal = []
    for largura_sinal in (3, 4, 5, 6, 8, 12, 16):
        maximo_sinal = 2 ** (largura_sinal - 1) - 1
        limite = B_max(largura_sinal, maximo_sinal)
        primeiro = next(n for n in range(2**largura_sinal) if simula(n, maximo_sinal)[1])
        assert primeiro == limite
        celula = "—"
        if limite >= 1:
            cfa_sinal = CFA(largura_sinal, limite, "int", M=maximo_sinal)
            assert not valida_modelo(chcs_pre(cfa_sinal), invariantes_pre(cfa_sinal))
            assert not valida_modelo(chcs_pos(cfa_sinal), invariantes_pos(cfa_sinal))
            celula = "✅"
        linhas_sinal.append((largura_sinal, maximo_sinal, limite, primeiro, celula))
    mo.md(tabela_md(["w", "M com sinal", "B_max", "menor n com overflow", "modelos à mão (Int)"], linhas_sinal) + r"""

    Com $w$ ímpar, $M_s+1=2^{w-1}$ não é um quadrado perfeito e o limite quase não cresce ao passar de $w$ par a
    ímpar (ex.: $w=4$: $B=4$; $w=5$: $B=9$).
    """)
    return


@app.cell
def _(mo, resumo_spacer):
    mo.md(r"""
    ## Conclusões

    - O CFA tem seis locais e a guarda de *overflow* em `upd_rt → error`, depois de $t:=t+2$. O mesmo objeto
      serve os dois sistemas de CHCs, o BMC, o interpretador e a terminação.
    - Spacer: """ + resumo_spacer + r""" Contornado com modelos à mão verificados cláusula a cláusula ($w$ até 64
      em `Int`, 16 em `BitVec`).
    - $B_{\max}(w)=(2^{w/2}-1)^2$: seguro com $B_{\max}$ e inseguro com $B_{\max}+1$, com traço concreto revalidado.
    - Terminação: $\rho=n-s$, provada em CHCs com e sem o invariante da §5; os casos em que o Spacer não respondeu
      estão listados na tabela da §7.
    - Nenhum resultado `unknown` foi usado como prova.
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