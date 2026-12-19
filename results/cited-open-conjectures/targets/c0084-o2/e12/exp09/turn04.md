REPORT:

**No counterexample in the prescribed bounds.** The adjacent-slice variant produced a zero endpoint with a genuine slice-degree rise, but every zero lower cover outside the slice still had exactly two positive upward reflection neighbors.

| Search | Two-maximum slices | Outcome |
|---|---:|---|
| \((3,4,4)\), \(k=2,3\) | 0 for either \(k\) | Tested all 52 coset minima of length at most 6 against all 30,958 tops of length at most 18. |
| \((3,4,\infty)\), \(j=0,1,2,3\) | 85, 246, 304, 114, respectively | At top-length bounds 11, 15, 19, 23, none of the 749 realized slices had \(q_w((pr)^jg)=0\). |
| \(B_3+d\), at most six insertions | 224 of 3,037 tops | In 18 tops, \(y=bcbd\) had zero defect and a positive upward neighbor of strictly larger slice degree. Of 54 outside lower-cover incidences, 39 had zero defect, including 14 at the designated \(x=bcb\). All 39 had exactly two detectors. |

The smallest realized rise shows why it is not a counterexample. Take \(J=\varnothing\), \(m_{ab}=3,\ m_{bc}=4,\ m_{bd}=6\), all other pairs commuting, and
\[
w=bacbacbd,\qquad x=bcb\lessdot y=bcbd\lessdot z=bacbd.
\]
Here \(\ell(w)=8\) and \(|I_w|=72\). In the slice \(\langle bab,c\rangle y\), the degree rises from 2 at \(y\) to 3 at \(z\); the full degrees are \(d_w(x)=d_w(y)=8\) and \(d_w(z)=9\). The **complete** upward list at \(x\), with full degrees, is `abcb:8, bacb:9, bcba:8, bcbc:9, bcbd:8`. Thus `bacb` and `bcbc` already detect the positive defect above \(x\).

Degrees were counted using every single-letter deletion of a reduced word at the upper endpoint, retaining nonreduced deletion products so that reflection jumps were included. The planted-slice mechanism is exhausted at these bounds; this supports, but does not prove, the corrected assertion.
