REPORT: No counterexample through \(\ell(w)=14\). In the \((4,6,2)\) triangle group with \(J=\varnothing\), the exhaustive search found 128 pairs \((x,w)\) with \(q_w(x)=0\) and positive defect somewhere above \(x\). **All 128 had a positive-defect upper cover of \(x\)**, so none required a longer reflection edge to detect the defect.

| Top length | Tops tested | Zero-defect vertices below a positive vertex | Lookup failures |
|---|---:|---:|---:|
| 0–12 | 561 | 68 | 0 |
| 13 | 210 | 20 | 0 |
| 14 | 286 | 40 | 0 |

The proposed mechanism failed before the lower-cover test. Across all tops, \(c\langle a,b\rangle c\) produced 770 nontrivial split slices and \(a\langle b,c\rangle a\) produced 1,660. **Neither subgroup produced an upward edge on which the slice degree increased**, even allowing positive defect at the source. Thus both requested rise counts—with and without a zero-defect lower cover—were zero for each subgroup.

The computation used exact integer simple-root matrices. Full reflection degrees included every single-letter deletion from a reduced word, even when the remaining word was not reduced. The delayed-rise hypothesis is ruled out in this range; the results support the lookup implication but do not settle it beyond length 14.
