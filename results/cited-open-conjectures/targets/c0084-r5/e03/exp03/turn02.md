REPORT:

**No counterexample occurs in the prescribed family.** All 636 length-additive alternating tops of length at most 15 were tested. Exactly 186 pairs had \(q_w(x)=0\) and a positive-defect witness above \(x\); every one had a positive upward reflection neighbor retaining both \(p\) and \(q\).

| Factors | Distinct tops | Maximal-base pairs | Zero-defect bases | Zero bases with positive witness above | Failures |
|---:|---:|---:|---:|---:|---:|
| 2 | 98 | 2,478 | 1,884 | 8 | 0 |
| 3 | 538 | 42,160 | 26,862 | 178 | 0 |

The proposed **split loss never occurred**. In 114 of the 186 pairs, all positive upward neighbors retained both descents. In 36 pairs, some retained only \(p\); in the remaining 36, some retained only \(q\). No positive upward neighbor retained neither descent. Exactly 50 pairs had only one positive eligible neighbor.

**Explicit near miss:** take \(w=\texttt{paqpa}\cdot\texttt{qb}\cdot\texttt{pqp}\) and \(x=\texttt{abpqp}\). The full interval has 150 elements, and \(d_w(x)=\ell(w)=10\). The complete eligible upward-neighbor degree list is \(\texttt{aqbpqp}:11,\ \texttt{pabpqp}:10,\ \texttt{qpaqbpqp}:10\). Thus \(\texttt{apabqp}\), of degree 11, loses \(q\), but \(\texttt{aqbpqp}\) still certifies the assertion: it is a reduced suffix of \(w\), and deleting its second letter gives \(x\).

Degrees were counted in full subword intervals by reversing all single-letter deletion edges, including deletions with nonreduced results. Positive witnesses were propagated separately along Bruhat covers. The bounded family therefore supports the assertion without settling it for the full amalgam.
