REPORT:

**The Gaussian-binomial hypothesis is false, but no counterexample to Wilson’s conjecture was found.** Among all 2,951 nonzero off-diagonal Schur coefficients through \(n=11\), the Gaussian expansion certified positivity for every \(d\) exactly when \(\mu=(n)\). On the remaining pairs, 104,292 exact evaluations of \(C_d\) had no negative coefficient.

The first obstruction is \(\mu=(2,1)\), \(\lambda=(1,1,1)\). The exact Schur numerator is
\[
[s_{(1,1,1)}]J_{(2,1)}=(q-t)(1-t)(1-t^2),
\]
so with \(u=q^{-1}\) and \([m]_u=(1-u^m)/(1-u)\),
\[
C_d=u^2[d+1]_u[d]_u[2d]_u.
\]
Since \(C_0=0\), Gaussian inversion gives
\[
A_3=C_3-(1+u+u^2)C_2+(u+u^2+u^3)C_1,
\qquad [u^5]A_3=9-14+4=\mathbf{-1}.
\]
Thus the proposed certificate fails even though the displayed product proves \(C_d\) is nonnegative for **every** \(d\) for this pair.

| Sizes | Nonzero off-diagonal pairs | Certified for all \(d\) | Negative \(A_j\) |
|---|---:|---:|---:|
| \(1\le n\le10\) | 1,581 | 128 | 1,453 |
| \(n=11\) | 1,370 | 55 | 1,315 |

The failure is structural. Writing \(f_R(q)=[t^R s_\lambda]J_\mu\) for the leading coefficient, Gaussian inversion gives
\[
A_R=\frac{u^n f_R(u^{-1})}{(1-u)^n}\prod_{i=0}^{R-1}(u^R-u^i).
\]
If \(R>n\), this nonzero Laurent polynomial vanishes at \(u=1\), so it **must** have a negative coefficient. The exact numerators computed from (2.3)–(2.4) had \(R=n+n(\mu)\) for every nonzero pair tested, forcing this obstruction for every nonrow \(\mu\) in the table.

For each of those 2,768 obstructed pairs, I evaluated the recovered expansion at every \(1\le d\le 2R+2\), reaching \(d=114\). Of the 104,292 checks, 88,168 were outside the research log. They support Wilson’s conjecture but do not settle it.
