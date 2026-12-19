REPORT:

**The Gewirtz support admits no signing \(W\) with \(WW^\top=11I\).** The specified \(\mathrm{PSL}(3,4)\) orbit has 56 vertices. Its disjointness graph has 280 edges and parameters \((56,10,0,2)\), and \(B=I+G\) satisfies \(BB^\top=9I+2J\). After normalizing diagonal signs to \(+1\), the 1,260 nonadjacent-row equations in 280 edge variables have coefficient rank **224** and augmented rank **225** over \(\mathbb F_2\).

**Exact certificate:** take all 15 row-pair equations among \(R=\{1,2,4,5,8,10\}\). To reproduce the labels, encode \(a+bt\in\mathbb F_4\) by \(a+2b\), with \(t^2=t+1\). Normalize each projective point’s first nonzero coordinate to 1 and number the resulting triples lexicographically from 0. Number the orbit members from 0 in lexicographic order of their sorted six point indices.

The following are all columns of \(B\) meeting at least two rows of \(R\), with their incident rows in \(R\):
```text
25: 4,8,10    26: 5,8,10    32: 1,2,10    35: 1,2,8    37: 1,4,5
39: 2,4,5     44: 2,5,10    49: 2,4,8     51: 1,5,8    54: 1,4,10
```
Each row pair occurs in exactly two triples, so its orthogonality equation requires the four corresponding sign bits to sum to 1 modulo 2. In the XOR of all 15 equations, each of the 30 sign bits occurs exactly twice: its row is paired with each of the other two rows in its triple. The result is **\(0=1\)**.

This rules out the proposed lift at \(s=10\). It supplies no counterexample to Payne’s conjecture and, by itself, excludes no other support.
