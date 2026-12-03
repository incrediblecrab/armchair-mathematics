REPORT:
**No counterexample through \(\ell(w)=20\) for \(J=\{a,b\}\).** Lengthening the braid from \(3\) to \(4\) or \(6\) produced zero-defect bottoms with positive defect above them, but every such pair had **exactly two** eligible detectors, at least one a Bruhat cover.

| \(m_{bc}\) | Maximal tops | Pairs \(x\le w\) in \(M_J\) | Zero-defect pairs | Zero pairs with positivity above | Detector histogram |
|---:|---:|---:|---:|---:|---|
| 3 | 30 | 426 | 212 | 0 | empty |
| 4 | 194 | 9,501 | 4,837 | 8 | 2 detectors: 8 pairs |
| 6 | 549 | 43,534 | 24,056 | 8 | 2 detectors: 8 pairs |

For \(m_{bc}=4\), the first marked pair occurs at top length \(19\). Take the reduced words \(w=\texttt{ababacbacbabacbabab}\) and \(x=\texttt{babcbabacbabab}\). Here \(\ell(x)=14\) and \(d_w(x)=19\), so there are exactly five upward reflection images in \(I_w\). Four belong to \(M_J\); their full degrees are:

| Eligible image | Length | \(d_w\) |
|---|---:|---:|
| `ababcbabacbabab` | 15 | 19 |
| `babacbabacbabab` | 15 | 20 |
| `babcbabcbacbaba` | 15 | 20 |
| `abababcbabacbabab` | 17 | 19 |

Lengths and order were recomputed separately in each diagram using integral root matrices. All single-letter deletions of reduced words contributed reflection edges, including noncovers. Positive defects were marked on the full ideal and propagated down covers before testing detector eligibility. For \(m_{bc}=6\), the first marked pair occurred one length earlier, at \(18\), but the detector count did not drop. The proposed last-detector mechanism has no support within this bound; the general assertion remains open in this experiment.
