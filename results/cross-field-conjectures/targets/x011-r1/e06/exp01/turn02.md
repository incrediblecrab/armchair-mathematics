REPORT:

The inverse-majority Gram bound closes the \(n=4,6\) gaps. Combined with the logged endpoint-shell bound and deletion, it gives the **exact maximum of \(\min(S_1,S_2)\)**: \(11/16\) for \(n=4,5\), and \(21/32\) for \(n=6,7\). These are the classical values, so no parallel qubit strategy gives both receivers a strict advantage at these four sizes. This test does not settle every \(n\ge4\).

Exact enumeration of the \(2^n\) sign strings gave \(\mathbb E[1/w]=\beta\) and the proposed block Gram matrix in both cases. Weighted Cauchy therefore gives \(F^2\le\beta(P+uD)/(1+u)\). In particular, the transverse estimate is valid even for nonsaturated decoder vectors: dropping the nonpositive term \(-\gamma\|\sum_{j<n}t_j\|^2\) leaves coefficients \(d\) on the first \(n-1\) squared norms and \(d-\gamma>0\) on the last, so substituting \(\|t_j\|^2\le1-a_j^2\) gives \(D\).

| \(n\) | \(\beta\) | \(U\) | \(\max P\) | \(\max(P+UD)\) | Slack \(\beta(1+U)-\max(P+UD)\) |
|---|---:|---:|---:|---:|---:|
| 4 | \(3/2\) | \(1/3\) | \(3/2\) | \(35/18\) | \(1/18\) |
| 6 | \(15/8\) | \(5/27\) | \(15/8\) | \(259/120\) | \(23/360\) |

These are exhaustive maxima on \(\ell\le n-1\), not grid estimates. Cutting the ordered simplex at \(\ell=n-1\) leaves \(2n-1\) vertices. The quadratic is convex at both endpoints: the smallest eigenvalue of half its Hessian at \(U\) is \(1/6\) for \(n=4\) and \(143/648\) for \(n=6\), and is larger at zero. The **36 rational vertex evaluations** attain the maxima at \((1^{n-1},0)\) for \(u=0\) and \((1^{n-2},0,0)\) for \(u=U\). Affinity in \(u\) proves \(P+uD\le\beta(1+u)\) throughout \([0,U]\).

For \(U\le u\le1\), if \(W\ge B\), then \(P\le\beta\) and \(D\le d(n-B)=\beta\). If \(W\le B\), Jensen gives \(F^2\le[B+u(n-B)]/(1+u)\), decreasing in \(u\) and equal to \(\beta^2\) at \(U\). This finishes \(\ell\le n-1\). On the complementary shell, the logged comparison \(\beta^2-2\beta c-u_0c^2>0\) has exact slacks \(575/16128\) and \(20712479/36633600\), respectively. Deletion covers the next odd size because \(\beta_{n+1}=(n+1)\beta_n/n\).

Thus Eq. (61) gives \(\min(S_1,S_2)\le(S_1+S_2)/2\le1/2+\beta/(2n)\). Equality is attainable: encode the majority symbol as a computational-basis state, breaking ties toward symbol 1; use the unnormalized Choi matrix \(J=|000\rangle\langle000|+|111\rangle\langle111|\); and let both receivers measure in that basis for every query. \(J\) is a sum of projectors with output partial trace \(I_2\), and the readout effects are complementary projectors. For each string, both receivers answer exactly \((n+|\sum_j s_j|)/2\) of the \(n\) queries correctly. This attains the cap, not a counterexample.
