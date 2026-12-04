REPORT:

**No counterexample exists in the proposed family.** All 7,224 mixed or self-glued seed/twist cases had a base satisfying both conclusions. However, **336 antipodal base pairs had the predicted polynomial but a failed join**. Thus a polynomial match alone does not certify a lattice.

The exact enumeration covered all \(\binom{20}{8}=125{,}970\) additions to \(C\), in 2,247 orbits under 64 symmetries preserving \(C\). Transversal ranks and singleton checks on all flats left 1,214 labeled seeds in 42 orbits: 528 seeds in 20 orbits with private block sizes \((3,5)\), and 686 in 22 orbits with sizes \((4,4)\).

The prioritized seeds did not occur. **Every admissible partition** allowed its private blocks to be ordered so that adjoining them to \(C\) raised rank \(2\to3\to4\). For each pair of normals in a new block, their span contained an earlier normal. This also explains the positive result: concatenate the two private block orders after \(C\). Restricting to any last-block hyperplane leaves exactly the earlier arrangement, since earlier forms remain distinct and every other last-block form restricts proportionally to an earlier one. Deletion preserves the same block-order property. This gives an inductive factorization for every glue tested.

For each unordered pair of seed representatives and each of the eight projective twists, I compared every base up to antipodes with the six-block product. At every match I tested joins by intersecting all upper-bound masks.

| Private sizes of the two seeds | Seed/twist cases | Antipodal base pairs | Polynomial matches | Matches that were lattices |
|---|---:|---:|---:|---:|
| \((3,5),(3,5)\) | 1,680 | 3,870,720 | 768,992 | 768,992 |
| \((3,5),(4,4)\) | 3,520 | 8,448,000 | 1,200,688 | 1,200,688 |
| \((4,4),(4,4)\) | 2,024 | 5,060,000 | 516,644 | 516,308 |

**Rebuildable failed-join example—not a counterexample to the paper’s question.** In coordinates \((x,y,z,w,Z,W)\), use these 20 forms in the displayed order:
\[
(x,y,x-y,x+y),\quad D(x,y,z,w),\quad D(x+y,x-y,Z,W),
\]
where
\[
D(a,b,c,d)=(d,b-d,b+d,a-d;\ c-d,c,c+d,b-c).
\]
The shared blocks are \(\{x\}\) and \(\{y,x-y,x+y\}\); each semicolon separates two private blocks. All 768 transversals had rank six. The flat counts by rank were \((1,20,141,424,522,200,1)\), and every nonempty flat passed the singleton check.

Of the 2,500 antipodal base pairs, 260 had polynomial \(F_1F_3F_4^4\), where \(F_m=1+\cdots+t^m\). Two such bases give opposite lattice outcomes. Number the forms from bit zero, using masks of hyperplanes separating a region from the stated base.

- At **\((16,8,2,4,16,-4)\)**, masks \(160\) and \(272\) had 150 common upper bounds and exactly two minimal ones: \(18939\) and \(35323\). The intersection of all upper bounds was \(2555\), not a region mask. No join exists.
- At **\((16,8,32,24,40,32)\)**, all 61,072 distinct pair unions had an upper-bound intersection that was a region mask. Every join exists, so this base gives a lattice with the same predicted polynomial.

The shared-\(C\) construction is therefore ruled out as a source of counterexamples. The question for general real nice arrangements remains open.
