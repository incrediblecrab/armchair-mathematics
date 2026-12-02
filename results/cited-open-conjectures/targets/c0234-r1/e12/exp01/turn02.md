REPORT:
**\(g(D(30,5))=34\).** The absence hypothesis is false: an explicit 34-cycle attains the paper’s lower bound \(g_{30}=34\). This pair is not a counterexample to Conjecture 1.

**Graph certificate.** Start at the all-zero edge of \(\Lambda_{30,5}\). Apply these 34 coordinate-0 increments modulo 5, alternating endpoints continuously, left first. The line break is after move 17; move 18 is on the right.
```text
1 1 1 1 1 1 1 1 3 1 4 3 4 1 1 2 1
2 3 2 3 2 3 2 3 1 3 3 4 3 3 2 1 2
```
At each move, hold the opposite endpoint fixed and solve (1) for the updated endpoint in order \(i=2,\ldots,30\), copying \(l_2\) to \(l_1\) immediately on a left move and keeping \(r_1=0\). Both endpoints returned to zero. The cyclic vertex list had **34 distinct side-labeled vertices, zero cyclic backtracks, and all \(34\cdot29=986\) incidence residuals zero**.

**Exhaustive search.** With \(e_0=1\), the complementary trace-signature join accounted for all \(4^{16}\) normalized words. The cumulative survivor counts after imposing \(S_1=\cdots=S_j=0\), starting with \(j=0\), were:
```text
j       0             1            2            3           4
count   4,294,967,296   858,993,459  171,715,028  34,366,078  6,877,690

j       5             6            7            8
count   1,376,065     271,660      49,164       8,738
```
Each constraint retained roughly one fifth of the preceding words; the final **8,738 count is of normalized weight words, not distinct cycles**. The lexicographically first survivor, `(1,1,1,1,1,1,1,2,2,4,3,3,4,1,3,3,3)`, produced the certificate above. Its eight integer matching sums were `(35,485,3430,13340,28635,31975,15780,2160)`, all divisible by 5.
