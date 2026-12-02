REPORT:

Neither deleted permutation embedding gives a counterexample. Both exact derangement proportions exceed \(89/325\); the smaller is \(13760713/24883200\), already greater than \(1/2\). This rules out the two proposed actions, not a counterexample elsewhere.

| Coset action | Degree | \(\lvert G\rvert\) | Derangements | Exact \(\delta\) |
|---|---:|---:|---:|---:|
| \(\Omega_8^+(2)/A_9\) | 960 | 174,182,400 | 96,324,991 | \(13760713/24883200\) |
| \(\Omega_{10}^-(2)/A_{12}\) | 104,448 | 25,015,379,558,400 | 16,009,898,189,747 | \(207920755711/324875059200\) |

**Exact class certificate.** Each entry below is \(\lvert C_G(g)\rvert\) for one distinct \(G\)-class meeting the stabilizer. Repeated entries denote distinct classes. An element fixes a coset exactly when its class meets the stabilizer, so subtracting the sum of the reciprocals in each column from \(1\) gives the reported \(\delta\).

| Order | \(\Omega_8^+(2)\): 17 hit classes | \(\Omega_{10}^-(2)\): 41 hit classes |
|---:|---|---|
| 1 | 174182400 | 25015379558400 |
| 2 | 3072, 46080 | 1179648, 35389440, 371589120 |
| 3 | 648, 1944, 77760 | 23328, 233280, 466560, 522547200 |
| 4 | 64, 192 | 6144, 6144, 92160 |
| 5 | 300 | 900, 100800 |
| 6 | 24, 288 | 288, 576, 864, 1728, 3456, 9216, 138240 |
| 7 | 7 | 420 |
| 8 | — | 64 |
| 9 | 27, 27 | 81, 162, 162 |
| 10 | 20 | 60, 480 |
| 11 | — | 33, 33 |
| 12 | 24 | 48, 144, 192, 576 |
| 14 | — | 28 |
| 15 | 15 | 90, 900 |
| 20 | — | 40 |
| 21 | — | 21 |
| 30 | — | 60 |
| 35 | — | 35, 35 |

To compute the fusion, I used every even cycle type on the stated binary module, including a transposition-conjugate representative for the second half of each split type. I tested conjugacy by mapping cyclic-module basis chains to chains with the same linear relations, quadratic values and polar pairings. The parity of \(\operatorname{rank}(h-I)\) distinguished conjugators in \(\Omega\) from those only in \(O\). For \(A_9\), the only fusion of distinct source classes was between the two halves of \((5,3,1)\). For \(A_{12}\), the only such fusions were \((8,4)\) with \((8,2,1^2)\), and \((4^2,2^2)\) with \((4^2,1^4)\).

The **order-15 check** distinguishes hit from missed classes of the same order. On \(\mathbb F_{16}\) and its binary dual, multiplication by a root of \(X^4+X+1\), paired with its inverse transpose, had full orthogonal centralizer of order \(15\), entirely in \(\Omega\). Its orthogonal class therefore splits into two \(\Omega\)-classes. Both are missed: a \((5,3,1)\)-permutation has no primitive fifteenth root as an eigenvalue, even on the original permutation module. Thus these two classes contribute exactly \(2/15\) in derangements, while the single order-15 class hit by \(A_9\) contributes \(1/15\) in **non**derangements.
