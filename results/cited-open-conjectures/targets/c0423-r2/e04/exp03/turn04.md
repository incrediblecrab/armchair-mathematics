REPORT:
**No counterexample among the first 64 prefixes.** The family preserves the control’s empty diagonal, but not its failure of representation. Already at \(k=1\), there are 238 off-diagonal orbits, and \(P(10,-472,-478)=1{,}128{,}205\).

The first two eligible primes are \(q_1=1{,}025{,}641=271^2+50\cdot138^2\) and \(q_2=1{,}030{,}681=791^2+50\cdot90^2\). Counting all \(w>0\) and \(0<u<v\) with \(u^2+v^2=t_k-25w^2\) gave:

| \(k\) | \(t_k\) | Nonempty \(w\)-slices | Orbits | \(r_f(t_k)\) | Least \(w\) |
|---:|---:|---:|---:|---:|---:|
| 0 (excluded control) | 22 | 0 | 0 | 0 | — |
| 1 | 22,564,102 | 143 | 238 | 3,808 | 6 |
| 2 | 23,256,391,213,462 | 102,851 | 242,896 | 3,886,336 | 5 |

The factor of 16 is exact: \(11\) occurs to odd valuation, excluding \(w=0\), and neither \(u\) nor \(v\) can vanish modulo 5. A diagonal \(|u|=|v|\) would force \(w\) even and \(s_k=u^2+50(w/2)^2\). But in \(\mathbb Z[\sqrt{-2}]\), each factor \(x_i\pm5y_i\sqrt{-2}\) reduces to a nonzero scalar modulo 5. Multiplying by these factors cannot cancel the \(\sqrt{-2}\) coefficient of \(3\pm\sqrt{-2}\) from the prime 11. Explicit enumeration confirmed **zero diagonals** among all \(2^{k+2}\) signed binary solutions for each \(1\le k\le12\).

For every \(3\le k\le64\), I verified an exact off-diagonal witness rather than computing a full count. For example, \(t_3=2{,}809{,}923{,}866^2+4{,}035{,}980{,}361^2+25\cdot147^2\). The largest \(w\) needed by the witnesses found was 6,543, at \(k=52\). **The empty-diagonal filter works, but it looks unpromising as a route to an omission.** These results favor Sun’s conjecture without proving it for untested prefixes or for all \(n>1\).
