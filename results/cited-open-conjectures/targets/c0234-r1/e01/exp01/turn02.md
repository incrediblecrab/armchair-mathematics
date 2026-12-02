REPORT:
**The hypothesis holds: \(g(D(k,q))=g_k\) for every \(2\le k\le12\) and every prime power \(q\ge4\).** Thus any counterexample must have \(k\ge13\). The computation does not decide the conjecture beyond this range.

For each proposed profile of half-length \(n=3,\ldots,8\), exact symbolic computation gave \(S_j=0\) for every \(1\le j\le\lfloor n/2\rfloor\). I also checked closure directly from adjacency equation (1), independently of the matching-polynomial criterion. For weights \(e_1,\ldots,e_n\), set \(w_1=1\), \(w_{i+1}=1/(e_iw_i)\) for \(i<n\), and \(c=-e_nw_nw_1\). Use the color-increment type \((w_1,\ldots,w_n,d_1,\ldots,d_n)\), where \(d_i=-w_i\) for even \(n\); for odd \(n\), take \(d_i=-w_i/c\) at odd \(i\) and \(d_i=-cw_i\) at even \(i\). Starting at the zero edge and solving (1) at each new color returned **both endpoints to zero in every coordinate** at \(k=2n-4\). All increments are nonzero, so there is no backtrack, including across closure.

In odd characteristic, counting admissible parameters and common nonzero rescalings gives exactly
\[
(q-1)\bigl(q-2,\ q-3,\ q-3,\ q-2,\ q-4-\chi_q(2),\ q-3\bigr)
\]
distinct ordered weights from the six families, respectively, where \(\chi_q\) is the quadratic character. The only quadratic exclusion occurs at \(n=7\): besides \(0,\pm1\), exclude the roots of \((t-1)^2=2\). At \(q=5\), \(t=2\) works and gives the explicit length-14 type \((1,1,4,4,1,3,2,4,4,1,1,4,2,3)\). In characteristic two, any \(t\notin\{0,1\}\) works for \(n=3,\ldots,7\); the all-ones profile works for \(n=8\).

These circuits attain the paper’s lower bound \(2n\) at \(k=2n-4\). Projection under the cover preserves backtracklessness and gives the same length at \(k=2n-5\) whenever \(k\ge2\), covering the intervening odd dimensions.
