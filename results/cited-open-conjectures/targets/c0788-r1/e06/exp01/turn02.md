REPORT:

**No 17-point avoiding set exists in \(C_8^2\).** The exhaustive search gives \(g(C_8^2)=17\): every 17-point set contains an eight-point zero sum, while the independent descending-cardinality DP gave \(D_8(0)=0\) for the 16-point set \(C_8\times\{0,1\}\). This rules out \(n=8\) as a counterexample; it does not settle the conjecture for every \(n\).

| \(\lvert P\rvert\) | Avoiding \(P\subseteq H\), labelled | Affine orbits | Labelled one-point extensions in \(H\), counted by parent | 17-point completions |
|---:|---:|---:|---:|---:|
| 9 | 20,155,776 | 6,095 | 89,894,400 | 0 |
| 10 | 8,989,440 | 2,780 | 492,800 | 0 |
| 11 | 44,800 | 28 | 0 | 0 |
| 12–17 | 0 at each size | 0 | 0 | 0 |

**Root coverage.** A nine-point \(P\) avoids exactly when its total \(\sigma(P)\) is not in \(P\): deleting one point leaves the other eight. Translating by \(-\sigma(P)\) therefore gives a unique representative of total zero omitting the origin. There were 629,868 such representatives. The full affine root-orbit sizes and frequencies were \(128:9,\ 256:29,\ 512:152,\ 1024:467,\ 2048:1310,\ 4096:4128\). The extension counts independently recover the next two labelled totals after division by 10 and 11, respectively.

**Completion coverage.** Every 17-point set can be translated so at least nine points lie in \(H\), without changing any eight-point sum. For each orbit representative \(P\), the outside search checked every possible even outside count \(j\le 17-|P|\): \(j=0\) by avoidance of \(P\), \(j=2\) by pair compatibility, and \(j=4,6,8\) when applicable by testing \(\Sigma_j(Q)\cap(-\Sigma_{8-j}(P))\). No completion survived.
