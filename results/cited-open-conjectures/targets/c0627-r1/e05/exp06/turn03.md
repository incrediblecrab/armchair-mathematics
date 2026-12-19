REPORT:

**No counterexample exists in the uniform family.** For \(q=8,r=6,k=7\), all \(\binom{25}{14}=4{,}457{,}400\) labeled supports with seven copies per occupied cell have \(N_{56}>0\) for \(F=\{1,4\}\), using zero-based indices in \(A=(000,011,101,110,111)\). The same exhaustive test closed the uniform family for \(F=\{1,2,3\}\).

| Reflected columns \(F\) | Symmetry representatives tested | First column margin sufficed, weighted by orbit size | Most column margins tried |
|---|---:|---:|---:|
| \(\{1,4\}\) | 416,671 | 4,438,612 | 24 |
| \(\{1,2,3\}\) | 148,428 | 4,438,626 | 24 |

For every representative, complementing counts in the reflected columns gave an integral flow. After undoing the complement, the computation checked the cell caps, length \(56\), and all six coordinate sums directly.

**Exact certificate for a support that needed 24 column margins:** occupy every cell in rows 0 and 1, and columns 1–4 in row 2. For \(F=\{1,4\}\), select the following counts, with the last two rows zero:
\[
X=\begin{pmatrix}
4&7&0&2&7\\
4&1&5&7&7\\
0&0&3&7&2
\end{pmatrix}.
\]
These 56 terms have ordinary sum \((32,32,40,40,40,32)\). Independently summing the indexed weights \(\prod_{ij}\binom{7}{X_{ij}}\) over **all** valid profiles on this support gave \(N_{56}=3{,}934{,}529{,}239{,}303{,}719{,}003{,}430\) for \(F=\{1,4\}\) and \(N_{56}=5{,}273{,}100{,}969{,}134{,}574{,}769{,}515\) for \(F=\{1,2,3\}\). Both have \(N_8=0\): eight Boolean vectors summing to zero modulo eight must agree in every coordinate, but no cell has eight copies.

The separately referenced **98-term seed** has no cap matrix or term list in the supplied material. If it is uniform, its transpose is covered; otherwise it remains untested. The uniform route is ruled out, not the general conjecture.
