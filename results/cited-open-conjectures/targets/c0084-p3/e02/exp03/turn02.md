REPORT:

**No parity obstruction occurred through \(\ell(u)=11\), equivalently \(\ell(w)=15\).** Among 17,768 pairs \(x\le w\) in \(M_J\), exactly 10 had \(q_w(x)=0\) and positive defect somewhere above \(x\). Every one of those 10 had **at least two** positive upward reflection neighbors that themselves belonged to \(M_J\).

| Cumulative \(\ell(u)\) bound | Tops | Pairs | \(q_w(x)=0\) | Positive above zero-defect \(x\) | Same parity only | Opposite parity only | Both parities |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 132 | 3,614 | 2,280 | 2 | 0 | 1 | 1 |
| 11 | 333 | 17,768 | 10,289 | 10 | 0 | 5 | 5 |

The first length at which checking \(x\) alone failed was \(\ell(u)=9\). One example, in reduced words, is \(w=\texttt{2021021201212}\), \(x=\texttt{01201212}\). The same-parity witness \(z=\texttt{2021201212}\) has \(x<z\le w\) and \(d_w(z)=14\), whereas \(d_w(x)=\ell(w)=13\). The complete eligible upward-neighbor list, as **(word, full degree)**, is `010201212` (14), `012010212` (13), `021201212` (14), `201201212` (13), and `02021201212` (13). Thus the same-parity witness is not adjacent to \(x\), but two opposite-parity neighbors detect the defect.

I used the supplied integral Cartan matrices for exact word equality, enumerated each full \(I_w\) by subwords, and counted reflection edges by all single-letter deletions from reduced words, including deletions with nonreduced products. I propagated the parities of positive maximal representatives downward along Bruhat covers and tested neighbor maximality on the actual endpoints, without projection. This excludes the proposed mechanism throughout the tested range and supports the assertion there, not in general.
