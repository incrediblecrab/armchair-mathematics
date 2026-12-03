REPORT:

**No counterexample.** For every common-gap insertion from source ranks 5–8, blocking the inherited detector made the bottom defect positive. Unequal gaps did produce blocked detectors with zero bottom defect and a positive witness, but **all 263 such insertions had exactly one replacement detector**.

The search used all 166 single-detector \(P_3\) pairs: 12, 26, 48, and 80 in ranks 5, 6, 7, and 8, respectively. Both insertion signs were tried independently at each endpoint. Counts below are insertion choices, not distinct intervals. “Blocked” means the inherited reflection’s literal image is not maximal.

| Insertion gaps | Comparable | Blocked | Zero bottom + positive witness | Of those, blocked | Of those, blocked with no replacement |
|---|---:|---:|---:|---:|---:|
| Same | 4,752 | 360 | 1,512 | 0 | 0 |
| Unequal | 28,638 | 2,111 | 4,079 | 263 | 0 |

For the proposed \(B_6/P_4\) pair, the inherited swap \((2,5)\) sends \(x\) to \((-4,3,5,1,-2,-6)\), which lies below \(w\) but is not maximal. Nevertheless \(d_w(x)=33\) and \(\ell(w)=29\), so **\(q_w(x)=4\)**.

An unequal-gap case shows exactly how replacement works. Take \(x=(4,3,2,1,-5,-6)\) and \(w=(-3,-5,2,1,-4,-6)\). Here \(d_w(x)=\ell(w)=20\). The inherited swap \((3,5)\) is blocked, but the complete list of literal maximal upward images below \(w\) is:

| Reflection | Image | \(d_w\) |
|---|---|---:|
| Sign flip at 4 | \((-4,3,2,1,-5,-6)\) | 20 |
| Swap \((4,5)\) | \((5,3,2,1,-4,-6)\) | 21 |

In target rank \(m\), degrees counted all \(m^2\) signed reflections before any maximality filter. Ideal membership used componentwise comparison of sorted first blocks in the signed order. Positive witnesses were found independently by intersecting the interval with the positive-defect maximal representatives; detectors additionally required the **literal** reflected window to be maximal. Every one of the 5,591 insertions needing detection had a detector. This rules out the insertion hypothesis in the tested ranks, not a counterexample to §1.2 elsewhere.
