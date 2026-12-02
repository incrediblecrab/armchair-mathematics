REPORT:
**No counterexample or parity obstruction occurred** in the \((4,6,2)\) triangle for \(\ell(u)\le14\). Every zero-defect maximal start with a positive witness above it had exactly two positive upward reflection neighbors. Both were \(J\)-maximal, and at least one was a Bruhat cover.

| \(J\) | Tops \(w=uw_0(J)\) | Comparable maximal pairs | Zero-defect starts | Starts with a positive witness | Parity-separated starts |
|---|---:|---:|---:|---:|---:|
| \(\{a,b\}\) | 230 | 12,784 | 6,321 | 2 | 0 |
| \(\{b,c\}\) | 194 | 9,501 | 4,837 | 8 | 0 |

All ten eligible starts occurred at \(\ell(u)=13\) or \(14\). Six had a positive maximal witness whose parity was **not** one bit from \(\chi(x)\), but all ten also had positive maximal witnesses in exactly two one-bit classes. Checking the actual edges, rather than inferring adjacency from parity, found the two detectors in every case.

For an explicit example, take \(J=\{b,c\}\), \(w=\texttt{cbcbacbacbcbabcbcbc}\), \(x=\texttt{cbcbabcbabcbcbc}\). Here \(\ell(x)=15\) and \(d_w(x)=\ell(w)=19\). The complete upward \(J\)-maximal neighbor list is:

| Endpoint | Length | Full degree \(d_w\) |
|---|---:|---:|
| `bcbcbabcbabcbcbc` | 16 | 19 |
| `cbacbabcbabcbcbc` | 16 | 20 |
| `cbcbacbcbabcbcbc` | 16 | 20 |

The computation built each interval by reduced-word subwords using the integral Cartan matrices. Degrees counted both endpoints of every single-letter deletion edge, including nonreduced deletions; only witness propagation was restricted to covers. The parity obstruction is ruled out in the specified range, not in the whole group.
