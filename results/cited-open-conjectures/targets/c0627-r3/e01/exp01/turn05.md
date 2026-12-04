REPORT:

**Neither signed-diagonal family can give a counterexample.** For both proposed pairs, every admissible cap tuple of length \(10q-5\) has \(N_{5q}>0\) for every \(q=3^n\), \(n\ge2\). In fact, a witness can always use just one of the two diagonal types. This rules out the hypothesis, not counterexamples outside these families.

At \(q=9\), exhaustive enumeration gave the following counts by the *minimum* number of diagonal terms in a 45-term zero sum:

| Proposed pair | 1 term | 2 terms | 3 terms | 4 terms | No witness |
|---|---:|---:|---:|---:|---:|
| First | 704,000 | 474 | 20 | 2 | 0 |
| Second | 704,428 | 57 | 10 | 1 | 0 |

**Exact all-exponent check.** Write \(q=9+18m\), \(m\ge0\), which includes every requested power of three. For a diagonal \(w\), take \(t\) copies and set \(D=qH-tw\). The required total number of positive basis terms is \(P=(5q-t+\sum_iD_i)/2\). A witness exists for this template exactly when \(t\) is within its cap, \(-B_i\le D_i\le A_i\) for every \(i\), \(P\) is integral, and
\[
\sum_i\max(0,D_i)\le P\le\sum_i\min(A_i,B_i+D_i).
\]
Indeed, each positive basis count ranges over the entire indicated integer interval, and subtracting \(D_i\) gives its negative basis count.

For each nonzero \(w_i\) of each diagonal, the check used \(H=\operatorname{sgn}(w_i)e_i\) and \(t=\lceil(q-C_i)/|w_i|\rceil\), where \(C_i=A_i\) for \(w_i>0\) and \(C_i=B_i\) otherwise. These **nine templates** suffice for the first pair. For the second pair, its ten such templates plus three more suffice, written as \((w,t,H)\) with coordinates numbered from 1:
\[
(u,q-A_1,(1,0,0,2,2)),\qquad (u,c,u),\qquad (v,d,v).
\]

For each pair, the exact integer solver returned **UNSAT** for the cap constraints together with failure of every listed template. Thus the large-\(q\) conclusion is not an extrapolation from \(q=9\).
