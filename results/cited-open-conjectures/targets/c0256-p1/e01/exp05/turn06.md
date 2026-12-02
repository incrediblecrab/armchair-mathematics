REPORT: No counterexample was found. The dyadic-mask search rules out a smallest counterexample whose **odd part is periodic modulo 128**, even if its even part is refined to arbitrary dyadic depth. This supports the conjecture but does not settle it for larger odd periods.

In the paper’s critical odd-density window \((5/8,2/3)\), a period-128 odd mask selects exactly 41 or 42 of the 64 odd classes. A strict excess also requires some even \(e,2e\in A\): without such a pair, the paper’s layer inequalities give the \(5/8\) bound. After odd dilation, I exhausted the odd masks avoiding every progression \(z,z+e,z+2e\); the only feasible normalized steps were \(e=2,4\).

Let \(d_a\) be the selected density in the even class \(2a\bmod 256\), for \(0\le a<128\). Inverting the three pair-sum congruences ruled out some fibers. For the others, \(A\cap(A-t)\) must be sum-free for \(t=e,2e\); this gave inequalities \(d_a+d_b\le1\) that could be summed along a matching. The resulting bounds are upper certificates, not claimed optima.

| Odd classes selected | Normalized mask/step pairs checked | Certified \(2\sum_a d_a\) for surviving pairs | Needed to beat \(5/8\) |
|---:|---:|---:|---:|
| 41 | 415,360 | \(\le123\) | \(>156\) |
| 42 | 1,760 | \(\le103\) | \(>152\) |

The same obstruction excluded every tested mask at the highest odd density below \(2/3\) for periods 256, 512, and 1024. Lower odd densities at those periods were not exhausted.

The shifted-annulus search at \(n=12\) excluded all 22 tested center pairs. One instructive failed candidate is the union of residues \(3,4,5,7,9,11,12,13,15\bmod16\), \(17\bmod32\), \(33\bmod64\), \(64,65\bmod128\), and \(256\bmod512\). It has **2,568 elements**, eight above threshold, and **zero diagonal cubes**, but the exact congruence count is **721,944,576 ordered generator triples**. One witness is \(B_3(51,4,9)=\{4,9,13,51,55,60,64\}\). By contrast, the odd residues together with \(4\bmod8\) gave exactly **2,560 elements and zero triples**. The tested masks reach the bound; eliminating diagonal cubes did not let them exceed it without introducing mixed cubes.
