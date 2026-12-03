REPORT:

**No reversal occurred.** All 65 eligible seeds had strictly larger distance spectral radius than the complete tree before expansion, and all 390 comparisons after one through six rounds remained strictly larger. The seed counts for \(m=6,\ldots,12\) were \(2,2,5,5,6,20,25\).

The smallest gap **grew** with every round. Let \(g_k\) be the minimum of \(\rho(S^{(k)})-\rho(C_n)\) over the 65 seeds, where \(n=(m+2)2^k-2\). The exact certificates give \(a_k\le 10^6 g_k\le a_k+2\), with
\[
(a_0,\ldots,a_6)=(453197,\ 809334,\ 1548317,\ 3036006,\ 6012903,\ 11960948,\ 23841516).
\]
The minimum came from a nine-vertex seed at every depth. For the proposed six-vertex seed with arms \(2,2,1\), the gap increased from \([0.742403,0.742406]\) before expansion to \([33.390563,33.390565]\) after six rounds, at \(n=510\).

For each tree, the certificate used the positive integer vector \(x=D^{32}\mathbf1\). The minimum and maximum component ratios \((Dx)_v/x_v\) bound \(\rho(D)\); all ratios were computed with integers and rounded outward to multiples of \(10^{-6}\). In every comparison the rival’s lower bound exceeded the complete tree’s upper bound. This rules out the proposed reversal for the tested seeds and depths, not for larger cores or later rounds.
