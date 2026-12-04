REPORT:

No counterexample. Of 1,661 ordered triples within the width bounds whose three skew rows were edge-connected, exactly nine had base LR coefficient 3. **All nine transposed triples gave \((3,6,10,15)\) at \(M=(1,2,3,4)\)**, matching \(\binom{M+2}{2}\). The smallest seed by \(|\nu|\) was \(((5,2),(6,4),(8,6,3))\).

For the named seed, the second skew row admits exactly one, two, or three twos, each determining one LR tableau. Its transpose is \(((2,2,1,1,1),(2,2,2,2,1,1,1),(3,3,3,2,2,2,1,1,1))\). I counted each stretch of the transposed partitions directly: reading columns right to left, the integer recurrence appended each strictly increasing column compatible with its right neighbor and retained lattice-word prefixes with the prescribed content.

The transpose hypothesis is **ruled out for these nine seeds at every stretch**: by the degree-at-most-two bound in the notes, the exact values \(3,6,10\) at \(M=1,2,3\) already determine the quadratic branch. This does not settle the general conjecture.
