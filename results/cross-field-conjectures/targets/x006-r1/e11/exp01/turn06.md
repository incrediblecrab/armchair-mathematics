REPORT:

**The hypothesis is ruled out.** All \(168(2+4+8+16)=5{,}040\) reference-word/sign-pattern pairs admit a fair recipient map for every choice of nonnegative rational suffix magnitudes, chosen independently in all four rows. No counterexample was found.

| Suffix length | Pairs tested | One map works for all magnitudes | Exact linear arithmetic ruled out a blocking suffix |
|---:|---:|---:|---:|
| 1 | 336 | 336 | 0 |
| 2 | 672 | 672 | 0 |
| 3 | 1,344 | 1,326 | 18 |
| 4 | 2,688 | 2,278 | 410 |
| **Total** | **5,040** | **4,612** | **428** |

Labeled ownership-mask replay using the original prefix inequalities yielded 1,879 componentwise-minimal fair states across the 168 words. For the 428 remaining pairs, the solver used **one shared suffix magnitude matrix** and required every retained state and recipient sequence to fail. At a suffix prefix with deficit increment \(\Delta\), failure requires both \(Q+\Delta>0\) and \(D+\Delta>4x_j\) for every newly eligible repair magnitude \(x_j\). Thus equality passes. All 428 blocking queries were UNSAT. The 18 length-three cases all had three chores; four chores accounted for 86 of the length-four cases.

**The exclusion also holds after an arbitrarily long prefix over the reference alphabet** \((sx,sy,s,s)\), where \(s\in\{-1,1\}\) and \(x,y\in\{0,1,2,5\}\). The reconstructed references closed under all 5,376 reference–column transitions. The suffix checks used bounds valid for every history covered by a reference, allowing the two pool agents’ suffix magnitudes to differ. This rules out the proposed construction independently of reference ordering; it does not settle unrestricted mixed-manna existence or polynomial-time computability.
