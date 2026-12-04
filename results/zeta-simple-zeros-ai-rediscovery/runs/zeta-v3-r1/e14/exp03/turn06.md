REPORT:

**\(\kappa=0\) is the strongest unconditional density bound verified here.** With the definitions unchanged, the Lean proof is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The reported axiom audit for `Problem.answer` lists exactly `propext`, `Classical.choice`, and `Quot.sound`. The inequality holds at every height: for \(\varepsilon>0\), \(-\varepsilon N(T)\le 0\le N_0^*(T)\).

**What compiled on the repeated-division route.** The complete Lean text for `RepeatedDivision.interpolation` and its helpers is the Turn 3 block; the complete text for `scalar_envelope`, `scalar_moment`, and `invert_count_bound` is the Turn 5 block. Both exited successfully, without `sorry`.

- `interpolation` proves that for an entire \(f\), a convex set \(S\), and a list \(L\) of \(n\) nodes in \(S\), each occurring at most its analytic order, a bound \(|f^{(n)}|\le M\) on \(S\) gives
  \[
  n!\,|f(z)|\le M\prod_{r\in L}|z-r|\qquad(z\in S).
  \]
  Repeated nodes need no limiting argument. Writing \(f(w)=(w-r)g(w)\), `division_integral` integrates the derivative of \(t^{k+1}g^{(k)}(r+t(z-r))\) to obtain
  \[
  g^{(k)}(z)=\int_0^1 t^k f^{(k+1)}(r+t(z-r))\,dt .
  \]
  Each division gains the factor \(1/(k+1)\). `extract_factors` checks the remaining multiplicities using additivity of analytic order.
- `scalar_envelope` proves, for \(c>0,\ n\ge1,\ u\ge0\),
  \[
  u^n e^{2u-ce^{2u}}\le (C\log(n+2))^n e^{-u},
  \qquad C=e^{3b}(1+b/\log 2),\quad b=1+3/c .
  \]
  `scalar_moment` proves integrability on \((0,\infty)\) and the integral bound \((C\log(n+2))^n\).
- `invert_count_bound` proves that \(n\ge0,\ A\ge1,\ n\le A\log(n+2)\) imply \(n\le2A\log(2A)\).

**The remaining denominator bridge works on paper, but was not compiled for Mathlib’s zeta.** Here is the argument, including the boundary term needed to make the derivative bound uniform in height. Put
\[
q(u)=\sum_{m\ge1}e^{-\pi m^2e^{2u}},\qquad P_s(u)=e^{su}+e^{(1-s)u}.
\]
Jacobi inversion gives \(q(-u)=e^u q(u)+(e^u-1)/2\), so differentiation at zero yields \(2q'(0)+q(0)=-1/2\). For \(\Re s>1\), Mellin integration term by term gives \(\pi^{-s/2}\Gamma(s/2)\zeta(s)=2\int_{\mathbb R}q(u)e^{su}\,du\). Splitting at zero and using inversion, the elementary term contributes \(1/(s-1)-1/s\). Thus
\[
\xi(s):=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)
=\tfrac12+s(s-1)\int_0^\infty q(u)P_s(u)\,du .
\]
Since \(P_s''-P_s'=s(s-1)P_s\), integration by parts twice leaves the boundary contribution \(2q'(0)+q(0)=-1/2\): indeed \(P_s(0)=2,\ P_s'(0)=1\), and the terms at infinity vanish. Consequently
\[
\xi(s)=\int_0^\infty (q''+q')(u)P_s(u)\,du .
\]

For \(a=\pi m^2e^{2u}\), the corresponding summand of \(q''+q'\) is \((4a^2-6a)e^{-a}\), bounded in absolute value by a constant times \(e^{-a/2}\). For \(u\ge0\), \(2m^2e^{2u}\ge m^2+e^{2u}\); summation therefore gives
\[
|q''+q'|(u)\le D e^{-(\pi/4)e^{2u}} .
\]
This decay justifies continuation and all \(s\)-derivatives under the integral: on each compact set of \(s\), the differentiated integrand is dominated by a constant times \(u^n e^{Bu-(\pi/4)e^{2u}}\) for fixed \(B\). On \(0\le\Re s\le2\), specifically, \(|\partial_s^nP_s(u)|\le2u^n e^{2u}\). The compiled scalar moment estimate then gives \(|\xi^{(n)}(s)|\le 2D(C\log(n+2))^n\), independently of \(\Im s\).

In the open critical strip the factor multiplying \(\zeta\) in \(\xi\) is holomorphic and nonzero, so zero orders agree. For any admissible list of \(n\ge1\) zeros up to height \(T\), apply interpolation at \(z=2\). Each distance is at most \(T+2\), and \(\xi(2)>0\). Using \(n!\ge(n/e)^n\) and taking \(n\)-th roots gives \(n\le A\log(n+2)\) with \(A=\max\{1,eC(T+2)\max(1,2D/|\xi(2)|)\}\). The compiled inversion bound now applies to **every** finite list. Since arbitrarily large total multiplicity would supply arbitrarily long lists, this gives \(N(T)=O(T\log T)\) on paper without presupposing finiteness.

The missing formal step is the differentiated theta representation for the entire completion and its order agreement with `riemannZeta`. Even completing that step would bound only \(N(T)\): repeated division gives no lower bound for \(N_0^*(T)\), so it does not yield a positive \(\kappa\).
