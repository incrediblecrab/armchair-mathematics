REPORT:

**No counterexample exists in the pinned order-32 or order-64 family.** If \(N=mg\), \(m\in\{32,64\}\), and \(g,2g\in A\), then every 3-cube-free \(A\subseteq\mathbb Z_N\) has \(|A|\le 5N/8\). The computation allows arbitrary masks on every row, so phase breaks, rotations, and dilations cannot rescue this hypothesis.

Pinning \(g,2g\) forbids cyclic `111` in every row by \(B_3(g,g,z)\). The table covers **every** row mask \(H=S(r)\) above the \(5m/8\) baseline. The last column gives the exact maximum weight allowed in row \(2r\bmod g\) by `111` and the two pinned-generator constraints alone.

| \(m\) | \(|H|\) | Masks up to rotation | Doubled-row cap : number of rotation classes |
|---:|---:|---:|---|
| 32 | 21 | 1 | 12: 1 |
| 64 | 41 | 3,234 | 22: 1,274; 23: 1,607; 24: 334; 25: 16; 26: 3 |
| 64 | 42 | 12 | 23: 10; 24: 2 |

To reproduce the caps, enumerate cyclic zero-gap sequences with entries in \(\{1,2,3\}\), length \(m-|H|\), and sum \(m\), up to rotation. For \(d=1,2\), set \(T_d=\{u\in H:u+d\in H\}\). For each \(s\in T_d+T_d\), the doubled row cannot contain both \(s+c\) and \(s+c+d\), where \(c=\lfloor 2r/g\rfloor\) and slots are modulo \(m\): those two slots complete \(B_3(dg,r+gu,r+gv)\) for \(u+v=s\pmod m\). The carry is a common rotation. Maximizing the target weight requires only a four-state dynamic program: retain the last two bits, reject `111` and forbidden pairs, and require the ending state to equal the starting state.

**Why the local caps settle the score:** each doubled row has at most two source rows. At order 32, two above-baseline sources gain at most 2 slots together, but their target loses at least \(20-12=8\). At order 64, they gain at most 4 together, but their target loses at least \(40-26=14\). Thus every surplus is paid for without counting any target deficit twice. This rules out the hypothesis, not counterexamples outside the pinned family; the general conjecture remains unresolved by this test.
