REPORT:

All **576** permitted XOR shifts gave the same exact optimum: **1,024 words**, density \(1024/2^{25}=2^{-15}=2^{-|B|}\). None reached the 1,025 needed for a counterexample.

The five-host majority family \(M\) had 224 words. For each shift \(z\), the conflict graph had a matching saturating \(C\setminus A\):

| Shift \(z\subseteq(\mathbb Z/25)\setminus D\) | Shifts tested | \(\lvert A\cap C\rvert\) | Matching size |
|---|---:|---:|---:|
| Empty | 1 | 188 | 36 |
| \(\{5\}\) | 1 | 36 | 188 |
| Other singleton | 14 | 0 | 224 |
| Size 2 | 105 | 0 | 224 |
| Size 3 | 455 | 0 | 224 |

Each matched pair had XOR contained in none of the 25 translates of \(D\). Thus every added word from \(C\setminus A\) forces the loss of a distinct word from \(A\). The bound is attained by \(A=2^D\): its complements are exactly the sets containing \(B=\{5\}\cup\{11,\ldots,24\}\), so every pair intersects in at least \(B\).

This rules out the tested switch. It does not bound families outside these unions or settle the general conjecture.
