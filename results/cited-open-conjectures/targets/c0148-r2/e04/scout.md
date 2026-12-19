I don’t have a counterexample. The strongest reduction is for **the three-column test**: the named size-21 target needs only four partitions, not a 48-partition Pieri inversion. There is also a family of exact zeros to discard from the size-12 search and a positive control for the size-42 recurrence.

**Three columns: use Macdonald’s dual Cauchy identity.** Comparing its Macdonald and Schur expansions gives
\[
[s_\lambda]P_\mu(X;q,t)=[P_{\mu'}(Y;t,q)]\,s_{\lambda'}(Y).
\]
The right side is a coefficient in the Macdonald basis with **swapped parameters**. Three \(Y\)-variables suffice. For the proposed pair, \(\mu'=(10,7,4)\) and \(\lambda'=(11,7,3)\); the entire dominance interval is
\[
(10,7,4),\quad (10,8,3),\quad (11,6,4),\quad (11,7,3).
\]
Thus one can extract the coefficient by triangular back-substitution with the three-variable first Macdonald operator, then multiply by the proposed normalization and the cell product (1.1). At swapped parameters \((q^{-h},q)\), the eigenvalue at \(\rho\) is \(\sum_{i=1}^3q^{-h\rho_i+3-i}\). For \(h=4,5\), the three exponents have distinct residues modulo \(h\) identifying their row, so distinct partitions cannot collide. The same reduction applies to every three-column target, with its own interval.

**Size 12: use integral Jack polynomials, and discard forced zeros first.** In Stanley’s integral Jack normalization, the \(q=1\) screen is exactly
\[
L_\lambda(h)=h^{12}[s_\lambda]J_\mu^{(-1/h)}.
\]
The factor follows from \((1-q^{-h})/(q-1)\to h\). Knop–Sahi’s tableau formula computes the *integral* Jack polynomial in the monomial basis, so evaluation at \(-1/h\) followed by inverse Kostka conversion gives an independent exact screen without specializing a potentially singular monic Jack polynomial. For \(h=1\), Macdonald duality and simultaneous parameter inversion also give the Laurent-polynomial identity
\[
J_\mu(X;q,q^{-1})=q^{n(\mu')-n(\mu)}J_{\mu'}(X;q,q^{-1}),
\qquad n(\mu)=\sum_i(i-1)\mu_i.
\]
Consequently, for \(\mu=(5,4,2,1)\), **every target with first row 5 vanishes identically** at \(h=1\): \(\mu'=(4,3,2,2,1)\) cannot dominate it. Those zeros are not cancellations between degrees.

**Six rows: the five adjacent transfers give exact positive controls.** For \(\tau=\mu-e_i+e_{i+1}\), \(1\le i<6\), there is no intervening partition. The first Macdonald operator gives the monomial coefficient \((1-t)(1+q)/(1-qt)\) for this gap-two transfer; subtracting \(K_{\mu\tau}=1\) gives \([s_\tau]P_\mu=(q-t)/(1-qt)\). At \(t=q^{-2}\), this yields, in the proposed normalization,
\[
f_\tau=f_\mu\,q^{-1}(1+q+q^2)
      =q^{160}(1+q)^{21}(1+q+q^2).
\]
These five coefficients check the sign and degree shift before the overlapping transfers begin. They do not settle the rest of the interval.

The classical sources used here are Macdonald’s *Symmetric Functions and Hall Polynomials*, Stanley’s *Some combinatorial properties of Jack symmetric functions*, and Knop–Sahi’s *A recursion and a combinatorial formula for Jack polynomials*.
