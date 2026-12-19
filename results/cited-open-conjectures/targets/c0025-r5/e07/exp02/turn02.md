REPORT:
Neither quadratic-refinement action of \(G_2(4)\) is a counterexample. The generators have exactly two orbits, of sizes \(2080\) and \(2016\). The degree-\(2016\) action gives the smaller derangement proportion, but both exceed \(89/325\).

| Type | Degree | Derangements \(D\) | \(\delta=D/251596800\) | \(325D-89|G|\) |
|---|---:|---:|---:|---:|
| \(\operatorname{Tr}(Q_0(a))=0\) | 2,080 | 107,444,232 | \(71061/166400\) | \(+12,527,260,200\) |
| \(\operatorname{Tr}(Q_0(a))=1\) | 2,016 | 94,881,800 | \(36493/96768\) | \(+8,444,469,800\) |

**Counting certificate.** For each representative \(g\), the scan tested \(Q_a(ge_i)=Q_a(e_i)\) on all six basis vectors for all \(4096\) labels \(a\). This is exact because \(Q_a\circ g-Q_a\) has zero polar form. The two point stabilizers had orders \(120960\) and \(124800\). If a parent class meets a stabilizer in \(m\) elements and fixes \(f>0\) points of that orbit, its size is \(|\Omega|m/f\) by double counting. Fusing the stabilizer classes this way gave **32 parent classes whose sizes sum to \(251596800=|G_2(4)|\)**, so no class was omitted.

**Complete zero-class lists.** Each matrix below represents one class and contributes \(1/|C_G(g)|\) to the indicated proportion. Read each string as six consecutive three-hex-digit columns. Within a column, the two-bit digits from least significant to most significant give \((x_1,x_2,x_3,y_1,y_2,y_3)\), with field digits \(0,1,\omega,\omega+1\) and \(\omega^2=\omega+1\).

| Order | \(|C_G(g)|\) | Degree 2080: fixes none | Degree 2016: fixes none |
|---:|---:|---|---|
| 3 | 60480 | — | `0020080200c0300c00` |
| 4 | 512 | `409004c5804818a400` | — |
| 4 | 768 | — | `001010007340400100` |
| 4 | 1536 | — | `01503701ae003c0880` |
| 5 | 300 | `0e3f73300332220929`, `3937251100512308ed` | — |
| 6 | 192 | — | `02200c023840200440` |
| 7 | 21 | — | `03e002038d00dc0500` |
| 8 | 32 | `3776ed29d8dcd69e07` | `e806c0d00038026023` |
| 10 | 20 | `2f0cba3200f2020389`, `cc47e7bef0c68e68ee` | — |
| 12 | 48 | — | `00400203c5000c0800`, `00401a005140400840`, `01803a014a400c0ec0` |
| 13 | 13 | `5e24117e9c664acdcd`, `6b03eb663cb5f1d8e2` | — |
| 15 | 15 | `2f08651300f2030247`, `39393a330051120c76` | `034035009f40740700`, `03501003e2c0640140` |
| 21 | 21 | — | `02000d00cc00040240`, `02f002011200dc0700` |

Odd-order classes alone already exclude both actions: orders \(13,15\) contribute \(2/13+2/15=56/195\) in degree \(2080\), and orders \(7,15,21\) contribute \(1/21+2/15+2/21=29/105\) in degree \(2016\). Both exceed \(89/325\). This rules out the hypothesis, not a counterexample in another action.
