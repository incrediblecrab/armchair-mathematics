REPORT:

**Neither quadratic-refinement action of \(\mathrm{Sp}_{2m}(2)\) gives a counterexample at any simple rank \(m\ge3\).** The smallest proportion in the exact computations was \(4321/13440\) for the rank-3 minus action, reproducing the benchmark. At rank 8 both signs give \(0.3234614848\) to ten decimal places, above \(89/325\approx0.273846\).

| \(m\) | \(\delta\), minus action | \(\delta\), plus action |
|---:|---:|---:|
| 3 | 4321/13440 | 3355/10368 |
| 4 | 32197871/99532800 | 3547381/10967040 |
| 5 | 50674092275/156661972992 | 237985643989/735746457600 |
| 8 | 1014843295843726787477450500753/3137447094845359132476702720000 | 1124946861611093425157874724669/3477838674475140544645300224000 |

**Exact count.** Fix a refinement \(Q\) of the tested sign and take \(h\) uniform in \(O(Q)\). Write \(C=\ker(h-I)\). The fixed refinements are \(Q+B(v,-)\) for \(v\in C\); they have the same sign as \(Q\) exactly when \(Q(v)=0\). Thus, if \(z(C)\) counts these zero vectors including \(0\), counting pairs of an element and a fixed refinement gives \(\delta=1-\mathbb E[1/z(C)]\). I computed the distribution of \(C\) by the stated descending-dimensional recurrence, counting subspaces through hyperplanes. The table therefore includes derangements of **all** orders.

**Certificate for untested ranks.** For \(m\ge5\), now choose \(Q\) of the *opposite* sign. If \(C=0\), then \(h\) fixes only \(Q\); if \(C\) is a singular line, it fixes exactly two refinements, both of \(Q\)'s sign. Reciprocal counting gives
\[
\delta_{\rm tested}\ \ge\ \Pr(C=0)+\tfrac12\Pr(C\text{ is a singular line}).
\]
To bound this exactly, put \(X=|C|\), let \(a\) count its nonzero singular vectors, and write \(I_j(x)=\prod_{i=0}^{j-1}(x-2^i)\). Conditional on even \(\dim C\), the means of \(I_j(X)\) for \(j=0,1,2,3\) are \(1,2,8,64\). Conditional on odd \(\dim C\), the means of \(aI_j(X/2)\) are the same. Indeed, Witt extension identifies independent tuple orbits with quadratic forms on their coordinates. Marking a singular first vector imposes one zero coefficient, and passing to its quotient divides the lift count by \(2^j\). All required forms embed in four hyperbolic planes. Each tuple stabilizer contains a transvection fixing the tuple, which exchanges the two Dickson parities, so the orbit counts apply on each parity separately.

Now \(P(x)=(4-x)(16-x)(64-x)/2835\) is at most \(\mathbf1_{x=1}\) on powers of four. The four exact moments give
\(\mathbb E_{\rm even}P(X)=\mathbb E_{\rm odd}[aP(X/2)]=1189/2835\). Each parity has probability \(1/2\), so for **both** actions,
\[
\delta_{\rm tested}\ge
\left(\tfrac12+\tfrac14\right)\frac{1189}{2835}
=\frac{1189}{3780}
=\frac{89}{325}+\frac{10001}{245700}.
\]
This rules out the proposed family, not counterexamples to Question 2.24 in other actions.
