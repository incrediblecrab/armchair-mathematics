REPORT:

**No counterexample exists in the proposed family.** Every matroid obtained from either seed by up to four nonprincipal modular-cut extensions has \(r-1\) distinct, strictly negative dual Chow zeros. The certificate covers unvisited generator sequences as well as the sampled ones. It does not settle Conjecture 7.3 for arbitrary matroids.

In fact, the same computation covers **every simple, coloopless matroid** of rank \(r\in\{9,10\}\) with \(3\le n-r\le7\). Let \(N_B\) be its number of bases. The following are exact lower bounds, uniform over those five ground-set sizes:

| \(r\) | \(-3^4G(-2/3)/N_B\) | \(8^4G(-1/8)/N_B\) | \(-64^4G(-1/64)/N_B\) |
|---:|---:|---:|---:|
| 9 | 501 | 2,379 | 1,178,842 |
| 10 | 7,452 | 4,237 | 2,494,497 |

The quartic \(G\) has positive constant and leading coefficients. The table therefore puts one root in each interval cut out by \(-\infty,-2/3,-1/8,-1/64,0\). Each gives two distinct negative reciprocal zeros of \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\); rank 10 has one additional simple zero at \(-1\). The seeds are simple and coloopless, and the extensions preserve both properties: a modular cut containing a rank-one flat is principal, and the old bases still span after extension.

**How to reproduce the uniform certificate.** Choose a uniformly random ordered basis and let \(b_i\) be the number of points entering the closure at step \(i\). For \(T\subseteq[r-2]\), split \(1,\ldots,r\) into runs \(\mathcal R(T)\) immediately after the positions in \(T\). Set
\[
K_b(t)=
\sum_{\substack{S\subseteq[r-2]\\ S\text{ has no consecutive positions}}}
t^{|S|}\sum_{T\subseteq S}(-1)^{|S|-|T|}
\prod_{[i,j]\in\mathcal R(T)}\prod_{h=i}^{j}
\frac{1}{b_i+\cdots+b_h}.
\]
Then \(G(t)/N_B=r!\,\mathbb E[K_b(t)]\). Indeed, average the paper’s EL-label flag counts over all point orders. Within a run, the probability of descending block minima is \(\prod_{h=i}^j b_h/(b_i+\cdots+b_h)\). Inclusion–exclusion selects the exact ascent set. The numerators cancel because exactly \(\prod_i b_i\) ordered bases induce the flag.

For each cut \(a/q\) with desired sign \(\sigma\), bound this expectation by exposing the basis order backwards. With \(k\) basis points and \(m\) unassigned fundamental supports remaining, let \(J\) count supports incident to the next point. Then \(b_k=1+J\) and \(\mathbb E[J]\ge 2m/k\), since simplicity gives every support size at least two. At the first step \(J\ge1\) by colooplessness. Recurse on \((k-1,m-J)\), keeping the suffix of \(b\). At \(m=0\) the remaining prefix is all ones; at \(k=2\) it is \((1,1+m)\).

At each leaf use \(\lfloor \sigma q^4r!K_b(a/q)\rfloor\). At each internal node minimize the floored average of the child bounds over distributions on the allowed \(J\) satisfying the mean constraint. Only point masses and two-point mixtures attaining mean \(2m/k\) need testing. Starting at \((r,m)\) for \(m=3,\ldots,7\) and taking the column minima gives the integers above.

**Direct search check.** Exact Sturm tests passed for 276 rank-nine and 355 rank-ten extension isomorphism types, in addition to the seeds. At depth four the smallest sampled adjacent log-root gaps were approximately \(1.762\) and \(1.682\), respectively. The rank-ten example is reproducible with seed blocks on bits \(0\!:\!3,4\!:\!7,8\!:\!12\), appending the next bit at each step. Its successive generator masks were
`(7184,784); (1832,7274,8387); (11878,16720,19081); (11436,12305,36099)`.
Closing under all modular pairs and independently applying the defining incidence inverse to its 11,544 flats recovered ascending gamma coefficients
\((414,169641,4474284,18729423,11382556)\). The square-free \(H^*\) had degree nine and Sturm variations \((9,0,0)\) at \((-\infty,0,+\infty)\). The observed gap narrowing is real, but the common rational separators rule out a collision throughout this search family.
