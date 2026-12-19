REPORT:
**0 of 729 lifts survived.** Every lift has a 36-term zero sum using at most three light indices. The minimum number of light indices needed was one for 97 lifts, two for 531, and three for 101. The screen also found a nine-term zero sum in 712 lifts, but no rejection depended on the nine-term reduction.

For each lift, I enumerated all 3,683 indexed light selections of size at most three, solved for the unique heavy counts \(c_i\in\{0,\ldots,8\}\), and counted each length-36 completion with weight \(\prod_i\binom{8}{c_i}\). These restricted indexed counts ranged from **89,712 to 28,736,064**, so \(N_{36}\ge 89{,}712\) throughout the family. No full DP was needed.

At the minimum, \(u=(0,1,2,0)\) and \(v=(0,0,0,2)\). An explicit witness takes heavy counts \((2,8,8,8,8)\) in the order \(h\), its coordinate-1, -2, and -3 flips, then \(t\), plus one copy each at residues \((0,-1,0,-1)\) and \((0,0,-1,-1)\). These 36 lifted terms sum to \((90,117,225,126)\equiv0\pmod9\). The proposed family is therefore ruled out as a source of counterexamples; the unrestricted conjecture is not settled by this test.
