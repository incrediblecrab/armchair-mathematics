REPORT:

**No counterexample.** All 298 labeled generic extensions of the tested non-Pappus seed satisfy formula (2) as a **polynomial identity**, including all 134 non-lexicographic extensions. With \(t=q^2\), the common-face determinant and the independently computed cyclic-flat product both equal
\[
[2]_t^4[3]_t^7[4]_t^2[5]_t^2[6]_t[12]_t^{13}.
\]

**Family tested.** In order, take \(A_1,A_2,A_3=(0,0),(2,0),(7,0)\) and \(B_1,B_2,B_3=(1,1),(5,1),(16,1)\). Form \(X_{ij}=A_iB_j\cap A_jB_i\), using homogeneous representatives with positive last coordinate. Change only the zero bracket \(\chi(X_{12},X_{13},X_{23})\) to \(+\), extending by alternation. Append two positive parallel copies of \(A_1\) and one of \(A_2\). The eight retained incidences force the edited bracket to vanish in any real realization by Pappus, so every tested affine dual is nonrealizable.

Rank-two localization gave 164 lexicographic and 134 non-lexicographic sign lists, or 149 representatives up to reversal of \(g\). Each affine dual had 3,922 feasible topes, 20 bounded topes, and 163 feasible vertices. Every vertex zero set was independent of size nine; every feasible face zero set is contained in one of these, verifying normal crossing. The matrices did change: their traces at \(q=2\) took 116 distinct values, while every determinant had residue **132677 modulo 1000003**.

**Exact certificate.** For each representative, cocircuit orthogonality determined the common faces of each pair of bounded topes. Summing \((t-1)^{\dim G}\) over those faces and conjugating by \(\operatorname{diag}((-q)^{|P^+|})\) gave a matrix over \(\mathbb Z[t]\). Its Bareiss determinant agreed with the displayed product at \(t=4\) and at every \(t=k^2\) for \(16\le k\le34\). The row sums of entry coefficient norms bounded every absolute coefficient of the difference by
\[
39081200113950676174074055582899751631441171683737600
\;<\;4\prod_{k=16}^{34}k^2.
\]
A nonzero integer polynomial vanishing at all those points would have its lowest nonzero coefficient divisible by their product. The bound rules that out. This exhausts the proposed generic extensions of this seed; it does not settle formula (2) for other affine oriented matroids.
