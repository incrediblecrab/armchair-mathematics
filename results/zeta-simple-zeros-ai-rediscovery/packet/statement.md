# Question

Let $\zeta$ be the Riemann zeta function, continued meromorphically to $\mathbb{C}$ with its only pole at $s = 1$. A *nontrivial zero* is a zero $\rho = \beta + i\gamma$ of $\zeta$ in the open strip $0 < \beta < 1$. Its *multiplicity* $m_\rho \ge 1$ is the order of vanishing of $\zeta$ at $\rho$; the zero is *simple* if $m_\rho = 1$. The *critical line* is $\beta = 1/2$.

For $T > 0$ define

- $N(T)$: the number of nontrivial zeros with $0 < \gamma \le T$, each counted $m_\rho$ times;
- $N_0^{*}(T)$: the number of distinct nontrivial zeros with $0 < \gamma \le T$ that lie on the critical line and are simple.

Prove, for as large a constant $\kappa$ as you can, that

$$\liminf_{T \to \infty} \frac{N_0^{*}(T)}{N(T)} \ge \kappa,$$

that is: for every $\varepsilon > 0$ there is $T_0$ such that $(\kappa - \varepsilon)\, N(T) \le N_0^{*}(T)$ for all $T \ge T_0$.

The proof must be unconditional: do not assume the Riemann Hypothesis or any other unproved statement.

## Background

Published results include the following lower bounds for the proportion of nontrivial zeros on the critical line: more than one third (N. Levinson, 1974), more than two fifths (J. B. Conrey, 1989), and more than five twelfths (K. Pratt, N. Robles, A. Zaharescu, D. Zeindler, 2020). The proportion of zeros that are simple and on the critical line is the quantity asked about here; it is at most the on-line proportion.

## Conventions

These are the conventions of `formal.lean`, which states the problem in Lean 4 over Mathlib.

- Only positive ordinates are counted ($0 < \gamma \le T$). Since $\overline{\zeta(\bar s)} = \zeta(s)$, the zeros are symmetric under $\rho \mapsto \bar\rho$, so counting $|\gamma| \le T$ instead gives the same ratio.
- "Nontrivial zero" is formalised as `riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`. Mathlib's `riemannZeta` assigns a value at $s = 1$; that point is outside the open strip and plays no role.
- The multiplicity is `(analyticOrderAt riemannZeta ρ).toNat`. The value $\top$ (function locally identically zero) would map to $0$; this does not occur for $\zeta$.
- The denominator `zeroCount T` counts zeros with multiplicity, as a finite sum `∑ᶠ` over the set of nontrivial zeros with $0 < \gamma \le T$. Lean's `∑ᶠ` returns $0$ on a set where the summand has infinite support; that set is in fact finite.
- The numerator `simpleCriticalZeroCount T` is the cardinality `Set.ncard` of the set of nontrivial zeros with $0 < \gamma \le T$, real part $1/2$ and multiplicity exactly $1$. `Set.ncard` returns $0$ on an infinite set.
- `SimpleCriticalLowerDensityAtLeast κ` is the $\varepsilon$-form of the liminf bound above. It is monotone in $\kappa$ and holds trivially for $\kappa \le 0$.
- The theorem `answer` in `formal.lean` is a template stated at $\kappa = 0$. Restate it with your own constant, replacing the hypothesis `hκ : κ = 0` by `hκ : κ = c` for your constant $c$, given as an explicit real number.
