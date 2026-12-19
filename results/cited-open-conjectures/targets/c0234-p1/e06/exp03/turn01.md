REPORT:

**\(g(D(22,11))=26\).** The search found a legal half-word, so \((22,11)\) is ruled out as a counterexample without an exhaustive census.

Over \(\mathbb F_{11}\), take \(s=Y+1\), \(A=s^6\), and \(g=6\). A lifted root is \(R=2+6s+9s^3+4s^4+8s^5\): modulo \(A\), both \(R^2\) and \(Y^{12}+4/(6Y)\) reduce to \(4+2s+3s^2+3s^3+3s^4+3s^5\). This gives the monic quintic \(c=(R+Y^6)/2\bmod A=7+2s^2+4s^4+s^5\). The resulting matrix peels to \(I\) in 13 nonzero shears. The half-word in forward order and its completing tail are:
```text
half:  1  7  7 10  5  9  7  3  9  1  2  6  6
tail:  2  9  3  5 10 10  3  7  7  6  4  3  1
```

**Replay under (1):** Start at the zero edge and apply the two rows consecutively, alternately incrementing \(l_0\) and \(r_0\), beginning with \(l_0\). Hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after coordinate 2. After move 25 the left vertex is zero and the right vertex is \((10,0,\ldots,0)\); move 26 restores the zero edge. Before closure, the 13 left vertices have 13 distinct \((l_0,l_2)\) pairs, and the 13 right vertices have 13 distinct \((r_0,r_2)\) pairs. This certifies a simple 26-cycle, attaining the paper’s lower bound \(22+4=26\).
