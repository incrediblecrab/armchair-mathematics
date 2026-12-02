REPORT:

No counterexample occurs among the **436 alternating-block tops** with \(\sum_i\ell(r_i)\le 9\). Of 13,798 zero-defect maximal starts, exactly 16 had positive defect somewhere above them. All 16 had a positive upward reflection neighbor in \(M_J\).

| Blocks | Tops | Zero-defect maximal starts | Starts with positivity above | Positive maximal neighbors at those starts | Minimum |
|---:|---:|---:|---:|---|---:|
| 2 | 48 | 700 | 4 | 2 starts had one; 2 had two | 1 |
| 3 | 144 | 3,816 | 12 | 2 starts had one; 10 had two | 1 |
| 4 | 244 | 9,282 | 0 | No eligible starts | — |

A sharp two-block example is \(w=\mathtt{bcba}\,\mathtt{bcd}\,\mathtt{bcbc}\), \(x=\mathtt{cdcbcb}\), with \(d_w(x)=\ell(w)=11\). Its complete list of upward maximal neighbors and degrees is \((\mathtt{bcdcbcb},11)\), \((\mathtt{cadcbcb},12)\), and \((\mathtt{abcadcbcb},11)\). Thus \(\mathtt{cadcbcb}=ax\) is the unique maximal detector, with defect \(1\).

Degrees were computed in each **full** subword interval by reversing all single-letter deletions from reduced words, including deletions yielding nonreduced products. Positivity above a start was tested before filtering neighbors for maximality. Although 236 four-block tops had positive defect somewhere, none had it above a zero-defect maximal start. The proposed family therefore supports the assertion within the tested bound, without settling it in general.
