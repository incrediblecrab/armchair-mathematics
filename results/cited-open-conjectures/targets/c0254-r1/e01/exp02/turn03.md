REPORT:

**The crossed-necklace hypothesis is dead.** Every necklace in the proposed family admits an exact 2-bisection (\(D=|B|-|W|=0\)), not just a 2-quasi-bisection. In fact, every admissible repetition count \(k\) realizes all three targets \(D=-2,0,2\). This rules out the family, not a counterexample elsewhere.

I used outer Petersen vertices \(i\) and inner vertices \(5+i\), with outer step 1 and inner step 2 modulo 5. Deleting spokes 0 and 2 gives ordered left ports \((0,5)\) and right ports \((2,7)\). There are 27 letters: one bare tile and two cap choices on each of 13 remaining edges. Exhaustive cap enumeration gave, for each root sign \(s\), exactly one positive-cap coloring of weight \(s\) and four negative-cap colorings of weight \(-s\). In every case the root had zero internal same-color neighbors.

**Finite certificate.** I enumerated tile spins, retaining exactly those with at most one same-color neighbor per vertex, and allowed equal signs across a join only if both endpoints had a free slot. Fix boundary state \(0\): both preceding right ports have sign \(-1\) and free slots. The table counts ordered blocks by their exact attainable targets when they **start and end in state \(0\)**.

| Block length | Only \(\{-2,0\}\) among targets | Only \(\{0,2\}\) among targets | All three targets |
|---|---:|---:|---:|
| 2 | 2 | 3 | 724 |
| 3 | 0 | 0 | 19,683 |

The rows exhaust \(27^2\) and \(27^3\) blocks. Every length \(n\ge2\) is a sum of twos and threes, so **any word** of that length splits into blocks that can each return to state \(0\) with weight zero. They concatenate, and the crossed closure is valid because swapping the two ports fixes state \(0\). To get a nonzero target, take a nonzero option in just one block; reversing all colors gives the opposite target. Three positive caps already force \(n\ge3\), so no admissible \(k\) is omitted.

Cap signs did change the spectrum without removing a target. With all five subdivisions on spoke \((1,6)\), `+++++` attained every even \(D\) from \(-10\) to \(10\), while `++-+-` attained every even \(D\) from \(-12\) to \(12\).
