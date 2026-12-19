REPORT:

**No counterexample.** The exact minimum among the sporadic actions checked was \(\mathbf{2197/7425>89/325}\), attained by the McLaughlin group \(\mathrm{McL}\) acting by conjugation on its 22,275 involutions.

**Certificate for the minimum.** The involutions form one conjugacy class, so this is the coset action with stabilizer \(H=C_G(t)\cong 2.A_8\). Its multiplicity-free character has constituent degrees \(1,252,1750,5103,5544,9625\), summing to 22,275. An element \(g\) fixes an involution exactly when \(C_G(g)\) contains an involution, equivalently when \(|C_G(g)|\) is even. The computed ordinary classes with odd centralizer were exactly:

| Element order | Centralizer order | Number of classes | Size of each class |
|---:|---:|---:|---:|
| 5 | 25 | 1 | 35,925,120 |
| 9 | 27 | 2 | 33,264,000 |
| 11 | 11 | 2 | 81,648,000 |

Thus \(D=265,749,120\) out of \(|G|=898,128,000\), and \(325D-89|G|=6,435,072,000>0\).

All four starting actions were farther from the threshold. Their counts came from exact fixed-point enumeration in point or ordered-pair stabilizers:

| Action | Degree | Derangements | Exact proportion |
|---|---:|---:|---:|
| \(\mathrm{McL}/\mathrm{PSU}_4(3)\) | 275 | 442,485,504 | \(4742/9625\) |
| \(\mathrm{Suz}/G_2(4)\) | 1,782 | 218,963,130,880 | \(6579421/13471920\) |
| \(\mathrm{Co}_2/(\mathrm{PSU}_6(2){:}2)\) | 2,300 | 19,887,091,259,904 | \(4843743/10304000\) |
| \(\mathrm{Ru}/{}^2F_4(2)\) | 4,060 | 83,594,796,480 | \(2232767/3897600\) |

The character searches ruled out **every multiplicity-free transitive action of \(\mathrm{McL}\) and \(\mathrm{HS}\)**: even the larger sets of character sums passing the necessary coset tests had minima \(2197/7425\) and \(13301/42240\), respectively, both attained by actual actions. The full \(\mathrm{Co}_3\) search did **not** finish: its character-table orthogonality check failed before enumeration, so only its individually computed actions count.

The sporadic hypothesis looks unpromising, but the scan was not exhaustive. These results support Question 2.24 without proving it; the Tits-group equality from the research log remains unbroken.
