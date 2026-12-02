REPORT:

**The hypothesis is confirmed.** If squarefree \(t=20n+2\) is divisible by \(3\) and \(n\) is omitted by \(P\), then \(\left(\frac{-t}{p}\right)=-1\) for **each** \(p\in\{11,17,23,29,41,47,191\}\). These were the only primes from 7 through 199 giving a complete exclusion by the synchronized-axis test. **No counterexample to Sun’s conjecture was found.**

The synchronization premise was checked on all 160 admissible pairs of residue vectors modulo 3 and 5. Of these, 96 already have a zero coordinate modulo 5, which gives a representation by Proposition 7.1. In another 48, the unique sign axis \(e\) with \(e\cdot v\equiv0\pmod3\) gives an integral vector \(2(e\cdot v)e/3-v\) of the same norm with a zero coordinate modulo 5. The remaining 16 pairs are precisely \(v\equiv2b\pmod5,\ v\equiv\pm b\pmod3\) for the same sign vector \(b\).

**Exact certificate at 11.** \(A^\mathsf TA=121I\). Its four sign-axis images are \((17,5,7),(5,17,-7),(13,-13,-5),(1,-1,-19)\). The first three have a zero coordinate modulo 5; the fourth has sign axis \((1,-1,1)\) modulo 5 but \((1,-1,-1)\) modulo 3. Division by 11 does not change this mismatch. The 48 signed permutations give 12 distinct conjugates and 12 distinct kernels. Enumeration of all \(11^3\) vectors gives:

| \(v\cdot v\bmod 11\) | Vectors per residue | Covered per residue | Kernels per vector |
|---|---:|---:|---|
| 0 | 121 | 121 | 1 for each nonzero vector; 12 for the origin |
| 2, 6, 7, 8, 10 | 132 | 132 | 2 |
| 1, 3, 4, 5, 9 | 110 | 0 | 0 |

An integer three-square vector exists since \(t\equiv2\pmod4\). Membership in a kernel makes the corresponding rotation integral, contradicting omission. Thus only \(n\equiv2,4,5,6,10\pmod{11}\) survive on this branch.

**Certificate for the prime scan.** For each \(p\), I enumerated all Hurwitz quaternions \(q\) of norm \(p\) up to sign and formed the integer matrices \(M_q:v\mapsto qv\bar q\). Their kernels modulo \(p\) gave \(p+1\) distinct planes. For each of the seven primes above, every plane had a rotation \(M_q/p\) that broke synchronization on all four input axes. Exhausting the projective vectors \((1,y,z),(0,1,z),(0,0,1)\) gave exactly **0, 1, and 2** covering planes per vector for \(\left(\frac{-v\cdot v}{p}\right)=-1,0,+1\), respectively. Squarefreeness rules out \(v\equiv0\pmod p\). No other tested prime completely covered the symbol-zero or symbol-\(+1\) class, even when the rotation could be chosen for the actual input axis.

For \(1{,}000{,}001\le n\le10{,}000{,}000\), the seven exclusions reduced the squarefree \(3\mid t\) branch surviving the prior mod-7 filter from **1,068,620 to 6,466** values. All 6,466 had verified integer representations. The largest least \(|w|\) in \(t=u^2+v^2+25w^2\) was 35, at \(n=8{,}419{,}817=P(-1209,-454,-489)\). The test narrows where a counterexample could occur; it does not prove that none exists.
