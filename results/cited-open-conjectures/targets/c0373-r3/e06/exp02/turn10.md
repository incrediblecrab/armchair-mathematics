REPORT:

**No counterexample was found.** For every \(401\le n\le432\), the weakest lower-half index was \(k=\lfloor n/2\rfloor\) at every tested depth. All 6,656 lower-half sites reached the stopping bound \(R=(3+\sqrt5)/2\) without a negative entry: the first common depth was 6 for \(n=401,402\) and 7 for \(403\le n\le432\). This excludes those sites as the location of a first negative; it does not certify the untested upper halves.

I computed the integer counts \(P_{n,k}=(n!)^2[z^{2n}](U_k-U_{k-1})\) from Gessel’s determinants and iterated \(L\) on integer stencils. Write \(\rho_j(k)=a_k^2/(a_{k-1}a_{k+1})\) for \(a=L^jP_n\). On the 12 sampled rows \(n=432,600,768,798\text{–}804,840,960\), all **38,819** lower-half comparisons with finite ratios, through the common stopping depth, gave the rigorous inequality
\[
\frac{n\log\rho_j(k)}{2^j}>\frac{2n}{k}+\frac{n}{n-k}.
\]
The strictly lower slope \(199/400\) tracked the prediction closely at \(n=6400,\ k=3184\): the scaled curvature at depth 11 was \(6.013108\), versus \(6.010150\) predicted. The exact values of \(\lfloor10^6\rho_j\rfloor\) at depths 10 and 11 were **2,617,179** and **6,849,628**: a missed stopping bound, then a pass.

The shifted-row surrogate gave **82 false positives** among 364 sites \(n=bt,\ k=t\), with \(b\in\{8,10,12,16,20,24,28,32\}\), \(2b\le t\le6b\), and \(bt\le2400\). All 82 had a negative first iterate **only for the surrogate**; the actual centers reached \(R\) at depths 1, 2, and 3 in 18, 46, and 18 cases, respectively. At \((n,k)=(2268,81)\), for example, \(\lfloor10^6\rho_0\rfloor\) was **999,921** for the surrogate but **1,243,830** for the permutation counts, rising to **5,844,212** at depth 3. Lower proportional slopes therefore look unpromising as a source of counterexamples. The evidence favors Conjecture 1.2 but does not prove it.
