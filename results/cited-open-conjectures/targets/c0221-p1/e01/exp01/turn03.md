REPORT:

The unequal residues \((0,1,2,3)\) do **not** destroy the top classical harmonic in \(G(4,1,4)\). The degree-30 line deforms, and all three dimensions in degree 26 also survive. This rules out the proposed counterexample for formal \(q\), not just at \(q=1\).

| Compressed degree \(B\) | Actual degree | Columns | Classical nullity | Formal nullity | Exact deformed ranks over \(\mathbb Q\) |
|---:|---:|---:|---:|---:|---|
| 5 | 26 | 56 | 3 | 3 | 53 at every \(q=1,\ldots,55\) |
| 6 | 30 | 84 | 1 | 1 | 83 at every \(q=1,\ldots,85\) |

**Rank certificate.** Order columns lexicographically by weak compositions \(b\) of \(B\), and rows first by \(k\), then lexicographically by weak compositions \(a\) of \(B-k\). Row \((k,a)\) has entry \(1+q(r_j+4a_j)\) in column \(a+ke_j\), and zero elsewhere. The classical ranks use \(k=1,2,3,4\) at \(q=0\); the deformed ranks use \(k=1,2\), sufficient by Proposition 1.2. At \(q=1\), the leading \(53\times53\) and \(83\times83\) minors have determinants **9** and **76** modulo 101, respectively. These give the formal rank lower bounds. For the upper bounds, every \(54\times54\) minor at \(B=5\) has degree at most 54 and vanishes at all 55 tested integers. Likewise every \(84\times84\) minor at \(B=6\) vanishes at 85 integers. Hence all those minors vanish identically.

The degree-30 line **changes as a polynomial subspace**: the nonzero leading \(83\times83\) minor makes the first 83 columns independent, so every nonzero formal kernel vector has a nonzero coefficient in the last column, \(b=(6,0,0,0)\). The classical alternant has zero coefficient there. Thus the unequal residues change the harmonic representative, not the dimension of its character space.
