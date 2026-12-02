REPORT:

**The square substitution produced no counterexample.** For all 105 eligible odd squarefree composite \(u\) in \(251\le u\le1500\) with \(\varphi(u)\le480\), removing every cyclotomic factor from \(E_u\), with multiplicity, left a single irreducible polynomial \(h_u\). In every case \(h_u(x^2)\) remained irreducible over \(\mathbb Q\). Thus the exact non-cyclotomic part of each mirror sum was \(2h_u(x^2)\): the removed factors stay cyclotomic after substitution, and no root of \(h_u(x^2)\) can be a root of unity.

Two exact tests settled all 105 cases. For **39**, a Sturm count certified a negative real root of \(h_u\), which cannot be a square in its real root field. For the other **66**, the computation found an odd prime \(p<300\) and a simple root \(t\) of \(h_u\bmod p\) that was a quadratic nonresidue. Hensel lifting gives an embedding of the root field into \(\mathbb Q_p\) under which the root is a nonsquare. In either case, Capelli’s criterion gives the irreducibility of \(h_u(x^2)\).

For the starting pair **\((255,510)\)**, \(E_{255}=h_{255}\) is irreducible of degree 64, with no cyclotomic factor to remove. Its certificate is \((p,t)=(7,3)\): \(E_{255}(3)\equiv0\pmod7\), \(E'_{255}(3)\not\equiv0\pmod7\), and \(3^3\equiv-1\pmod7\). The proposed splitting mechanism is therefore ruled out throughout the specified scan, not for mirror pairs in general.
