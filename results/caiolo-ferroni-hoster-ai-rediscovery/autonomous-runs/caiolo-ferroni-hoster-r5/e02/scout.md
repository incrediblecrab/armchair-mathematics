I don’t know a counterexample from the older literature. The Golay construction does give an exact search range: **\(K=2128\)**, and every proposed shortening in that range is realizable. That certifies the matroids, not a failure of real-rootedness.

1. **Golay paving matroids.** MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, is a classical source for the extended binary Golay code and its designs. Let \(O=B^c\), an octad. For a dodecad \(D\), put \(t=|O\cap D|\). The allowed codeword weights applied to \(O+D\) force \(t\in\{2,4,6\}\). Complementing \(D\) exchanges 2 and 6. The 2576 dodecads form a 2-design with 616 blocks through each pair, so the counts \(n_t\) satisfy
   \[
   n_2=n_6,\qquad \sum_t n_t=2576,\qquad
   \sum_t\binom t2 n_t=\binom82\,616.
   \]
   Thus \((n_2,n_4,n_6)=(448,1680,448)\). The condition \(|B\cap D|\le8\) retains exactly \(1680+448=2128\). The classical paving construction applies because each 9-set belongs to exactly one proposed hyperplane after the uncovered 9-sets are added. Shortening cannot increase intersections, and the new points occur only in the long block.

2. **Four-support transversal matroids.** Hall’s theorem and Edmonds–Fulkerson’s *Transversals and matroid partition* are the relevant matching tools. Columns with equal support here are **not parallel copies**: any four of one type can be matched, and those four span the type. This also justifies the interpolation bound. Along a flag, the proper counts of type \(i\) increase only as far as some \(q\le3\). Choosing the nested subsets of that type contributes \(\binom{m_i}{q}\) times a factor independent of \(m_i\); taking the whole type later contributes no further choice. Since matching rank sees at most four columns of a type, the admissible flag types are stable for \(m_i\ge5\). Four interpolation values per variable therefore suffice.

3. **Relaxed Fano duals.** The classical Fano/non-Fano representations, as in Oxley’s *Matroid Theory*, give an independent exact check with the requested labels. Use columns
   \[
   (110,\ 101,\ 011,\ 100,\ 010,\ 001,\ 111),
   \]
   where each string is a column of three integers. Over \(\mathbb F_2\) these give the XOR-labeled Fano matroid. Over \(\mathbb Q\) the determinant on \(123\) is \(-2\), the other six XOR lines remain dependent, and every binary basis still has odd determinant. Thus changing fields relaxes **exactly** \(123\). Repeat columns with the prescribed multiplicities and take a nullspace representation over the same field to check the dual without relying on the proposed dual-flat enumeration.

**Exact root-test technique.** For all three searches, the defining incidence algebra gives a check that avoids both interpolation and interval Möbius tables. Write \(Z_y(s,t)=y^{\rho_{st}}\). The dual kernel is \(Z_{-x}^{-1}Z_{-1}\), so Definition 2.4 gives
\[
(Z_{-1}-xZ_{-x})H^*=(1-x)Z_{-x}.
\]
After dividing by \(1-x\), the diagonal coefficient is 1. Hence, with the top \(t\) fixed, compute downward from \(H^*_{tt}=1\) by
\[
H^*_{st}=(-x)^{\rho_{st}}-
\sum_{s<u\le t}(-1)^{\rho_{su}}(1+x+\cdots+x^{\rho_{su}})\,H^*_{ut}.
\]
For a reported candidate, an integer polynomial from this recurrence and a rational Sturm count on its square-free part would settle the example directly. I have no such root-count deficit to report.
