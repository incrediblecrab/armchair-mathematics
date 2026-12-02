REPORT:
**The hypothesis is ruled out.** For \(G(65538,6)\) in one set at compressed degree \(7\), the formal harmonic dimension is exactly **101 for every ordered residue tuple**. This includes the proposed tuple at ordinary degree \(530243\). There is no counterexample in these blocks.

At \(q=1\) modulo \(65537\), the \(714\times792\) stack of orders \(m,2m\) had rank \(691\) for all 11 tuples tested. The proposed tuple gave a \(691\)-minor of residue \(38561\). The classical comparison is with the **full** stack: its rank is \(691\), whereas its first two orders alone have rank \(588\).

**Exact formal certificate.** Stack all seven feasible orders, giving \(924\) rows and \(792\) columns. In the transpose, slot \(k\) acts by
\[
U_k z^b=\sum_{j=1}^6 (u_j+qm b_j)z^{b+ke_j},\qquad u_j=1+qr_j.
\]
There are two families of row relations:

1. For \(1\le i<j\le6\), \(i+j\le7\), apply \([U_i,U_j]-qm(j-i)U_{i+j}=0\) to each monomial of degree \(7-i-j\). This gives \(239\) relations.
2. Writing \(z_I=\prod_{j\in I}z_j\), one additional relation is
   \[
   \sum_{I\subseteq[6]}(-1)^{|I|}
   \left(\prod_{j\in I}u_j\right)
   \left(\prod_{j\notin I}(u_j+qm)\right)U_{7-|I|}z_I=0.
   \]
   For each raising column \(j\), the terms indexed by \(I\) and \(I\cup\{j\}\), with \(j\notin I\), produce the same monomial with opposite coefficients. Thus the identity holds for arbitrary residues.

At \(q=0\), exact elimination modulo \(65537\) gave rank \(232\) for the first family and **233** after appending the additional relation, with a \(233\)-minor of residue \(65441\). These specialized relations are independent of \(r\), so at least \(233\) relations remain independent over \(\mathbb Q(q)\) for every tuple. The formal stack therefore has rank at most \(924-233=691\). Its classical specialization has a \(691\)-minor of residue \(10370\), giving the matching lower bound. Hence the formal nullity is \(792-691=101\), exactly the classical value. This settles the proposed test, not the general conjecture.
