REPORT:

No counterexample among the **94 nonspherical tops**. The proposed mechanism fails before the missing-mirror test: **none of the 893 upward same-chamber reflection edges from zero-defect starts reached positive defect**. All 11,293 same-chamber steps from a zero-defect start to a positive-defect endpoint went downward when measured at the actual endpoint \(tX_p\).

| Orbit seed | Tops | Maximal pairs \(x\le w\) | Zero-defect starts | Starts with \(q_w(x)=0\) and a positive witness above | Of those, with 1 / 2 / 4 eligible detectors |
|---|---:|---:|---:|---:|---:|
| \((5,4,3)\) | 47 | 21,992 | 2,639 | 33 | 1 / 24 / 8 |
| \((6,4,2)\) | 47 | 32,370 | 3,271 | 25 | 2 / 15 / 8 |

I computed the admitted points \(A\) by reduced-word subword recursion. Full degrees count the nine reflections fixing \(p\), plus one for each other admitted point on its nine coroot lines. For each admitted reflection I tested the length and maximality of \(tX_p\) itself, not its maximal projection.

For an explicit check, take \(w=X_{(-5,-3,-4)}\) and \(x=X_{(4,5,-3)}\). Then \(\ell(x)=42\) and \(d_w(x)=\ell(w)=48\). The complete eligible upward list consists of six reflections, all through the origin: those normal to \(e_1,e_2\) give length gain 3 and degree 48; those normal to \(e_1-e_3,e_1+e_3,e_2-e_3,e_2+e_3\) give gain 1 and degree 49. In particular, swapping coordinates 1 and 3 gives the positive eligible witness \(X_{(-3,5,4)}\).

All **58** zero-defect starts with a positive witness had an eligible detector. This supports the assertion for both tested orbits, not in general.
