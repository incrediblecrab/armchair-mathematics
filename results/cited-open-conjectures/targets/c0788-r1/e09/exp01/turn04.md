REPORT:

**The hypothesis holds at \(n=14\).** Every labeled capacity array meeting the pair-count bound admits a projected 14-point zero sum with slack at least 6. This gives \(g(C_{14}^2)=29\): there is no counterexample at \(n=14\), and the computation makes no claim for other \(n\).

Regenerating the arrays from the pair-count inequality gave **3,517,617 shapes** across 270 sorted parity-fiber size profiles. A labeling-independent sumset cardinality bound certified 3,517,127 shapes. For the remaining 490, exact DP maximized slack at length 14, parity sum zero and quotient sum zero. Anchoring one fiber by a **common** affine quotient change, while retaining every relative labeling of the other three, gave 10,294,116 evaluations covering **431,327,645 labelings with zero failures**.

The smallest optimal slack **among those residual labelings** was 17. One attaining array has nonzero capacities \(c_{0,6}=7,\ c_{1,2}=7,\ c_{2,5}=1,\ c_{2,6}=6,\ c_{3,2}=7,\ c_{3,3}=1\). Take respectively \(0,6,1,1,6,0\) points. The fiber totals are all even, the quotient sum is \(35\equiv0\pmod7\), and the slack is \(6+5+6=17\).

Every 29-point set meets the pair-count bound in some direction because each same-parity pair contributes to exactly one of eight directions. Exhaustive checks of all 576 cell restricted-sum cases and 16,129 nonempty sumset pairs in \(\mathbb F_7\) verified that slack 6 suffices to realize every longitudinal sum, so the projected selection lifts to an actual zero sum. For the matching lower bound, direct subset-count DP on the 28-point set \(C_{14}\times\{0,1\}\) gave **\(D_{14}(0)=0\)** among 40,116,600 subsets of size 14.
