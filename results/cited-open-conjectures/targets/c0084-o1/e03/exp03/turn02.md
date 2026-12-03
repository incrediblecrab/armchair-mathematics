REPORT:

**No counterexample through minimal quotient length 20** in affine \(C_3\) with \(J=\{0,2,3\}\). Across all 405 tops and 49,128 top–point pairs, exactly 200 pairs \((w,x)\) had \(q_w(x)=0\) and positive defect somewhere above \(x\). **All 200 had a positive upward coset neighbor.**

The proposed hidden diagonal occurred: 30 triples \((w,x,z)\) had a zero-defect start and a comparable positive point on such a diagonal, across 22 pairs \((w,x)\). The first occurred at top length 14. Of those 22 starts, six had exactly two positive upward neighbors and sixteen had exactly four. **Every one had a detector that moved the odd coordinate; for 12, those were the only detectors.** The search used projected subwords for comparability and checked the perpendicular-bisector adjacency test against direct reflection images.

A two-detector near miss illustrates why the hypothesis fails in this range. In doubled coordinates, take \(x=(2,-1,-2)\), \(z=(2,-3,0)\), and \(w=(0,5,2)\). Their minimal words, acting rightmost first, are `03210321`, `02321012321`, and `101232101231201`; append `02323` to each for its maximal lift. Their quotient lengths are \(8,11,15\) and their degrees in the top ideal are \(15,16,15\), so their defects are \(0,1,0\). The word for \(z\) uses positions \((2,4,5,6,7,8,9,10,11,13,15)\) in \(w\); the word for \(x\) uses positions \((1,3,4,5,6,9,10,11)\) in that word for \(z\). Thus \(x<z\), but their perpendicular bisector in undoubled coordinates is \(v_2-v_3=-1/2\), not an allowed mirror.

The **complete upward coset star** of \(x\) is:

| Quotient degree | Doubled points |
|---|---|
| 16 (defect 1) | \((2,-2,-1)\), \((2,3,-2)\) |
| 15 (defect 0) | \((-1,2,-2)\), \((3,0,-2)\), \((2,0,-3)\), \((-2,-1,2)\), \((4,-1,0)\) |

Swapping coordinates 2 and 3 already detects positive defect at \((2,-2,-1)\). Maximal lifting adds five to both the degrees and the top length, so this detector survives unchanged. The hidden-diagonal mechanism produces genuine nonneighbors, but none evades lookup in the tested range; larger lengths remain undecided.
