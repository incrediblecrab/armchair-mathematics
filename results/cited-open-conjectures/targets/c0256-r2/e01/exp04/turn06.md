REPORT:

**The 24-interval hypothesis is ruled out.** For every power of two \(N\ge2\), the exact maximum within this family is \(\lfloor 5N/8\rfloor\). No counterexample exists in the family; the unrestricted conjecture remains open.

The bound is attained by taking the entire row when \(r\bmod 8\in\{1,3,4,5,7\}\) and leaving it empty otherwise. At \(N=8\), exactly **0 of the 35 unordered generator triples with repetition** have all seven nonempty subset sums in those five residues. Reduction modulo 8 therefore certifies the construction for every \(N\ge8\). At \(N=2,4\), the odd residues attain the respective maxima \(1,2\).

**Finite exclusions.** At \(N=2,4,8,16,32,64,128\), the exact maxima were \(1,2,5,10,20,40,80\). Testing successive powers as the first possible counterexample, the necessary constraints were already UNSAT on the multiples of 4 for \(N=256,512\), and on the even residues for \(N=1024,2048,4096,8192\). Feasible smaller projections were not counted as counterexamples.

**Uniform exclusion for \(N\ge16384\).** This used one finite SAT computation, not extrapolation. Put \(H=N/2\) and \(B=\{a/2:a\in A,\ 2\mid a\}\). Then \(B\) has 12 interval rows. Proposition 2 and counting the repeated-generator cubes \((x,x,x)\) on the first two layers force a counterexample to satisfy
\[
|B|>7H/12,\qquad |B\cap2\mathbb Z|>H/4,\qquad |B\cap4\mathbb Z|>H/12.
\]

Write \(H=256s\), so \(s\ge32\) is a power of two. Lift grid index \(j\) to \(sj+\delta_{j\bmod4}\), where \(\delta=(0,3,6,-3)\). Include \(j\) in the grid set \(C\) when its canonical \(B\)-row contains both ends of \(sj+[l,h]\), using respectively
\[
[l,h]=(0,12),\ (-9,15),\ (-6,18),\ (-3,9)
\]
for the four classes modulo 4. These envelopes contain every applicable sum of one, two, or three offsets in the same row. Thus every grid cube would lift to a cube in \(B\). Counting the row points lost at the endpoints gives the necessary grid counts
\[
|C|\ge138,\qquad |C\cap2\mathbb Z|\ge58,\qquad |C\cap4\mathbb Z|\ge19.
\]

The resulting 256-point instance was **UNSAT** with 4 forbidden points and 71 forbidden doubling pairs transferred from the odd layer, plus 37,754 repeated-generator cube clauses. No further cube clauses were needed. The same instance applies to every power-of-two \(s\ge32\), closing the family-wide exclusion.
