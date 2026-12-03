REPORT:

No counterexample in the prescribed family. At each \(k=5,7,11\), I tested all 81 width-five gap vectors in \(\{0,1,2\}^4\) and all 32 width-six gap vectors in \(\{0,2\}^5\). The 339 normalized transition polynomials had **107,502 strictly positive coefficients, no negative coefficients, and no internal zeros**.

I used horizontal-strip branching and unitriangular subtraction to compute \([P_{\lambda'}(t,t^k)]W_{\mu'}(t)\), then included the full hook factor \(H_\lambda=\prod_{s\in\lambda}[k\,\mathrm{arm}(s)+\mathrm{leg}(s)+1]_t\). Arithmetic was over integers, with every denominator division checked for zero remainder. In every case the support was exactly
\[
[\,2k,\;k\,n(\lambda')+n(\mu)\,],\qquad n(\rho)=\sum_{i\ge1}(i-1)\rho_i,
\]
with coefficient \(1\) at both endpoints.

For example, the size-42 pair \(\lambda'=(12,10,8,6,4,2)\), \(\mu'=(14,10,8,6,4)\) at \(k=11\) had coefficients \(1,37,698\) in degrees \(22,23,24\) and \(860,41,1\) in degrees \(953,954,955\). The two-box displacement consistently delayed the first nonzero term to degree \(2k\), but produced no sign change. This rules out the tested grid as a source of counterexamples and supports, without proving, Conjecture 1.5.
