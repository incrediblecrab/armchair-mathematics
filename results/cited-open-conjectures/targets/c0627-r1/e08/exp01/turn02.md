REPORT:

**No counterexample: the 42 edge terms alone guarantee at least 1,339,092 indexed 28-term zero sums.** This rules out all \(\binom{10}{4}4^{18}=14,431,090,114,560\) choices of singleton projections and heights in the proposed length-46 family. It does not decide Conjecture 1.1 outside this family.

Subtracting an affine function of the projection from the height preserves every projected 28-term zero sum’s height sum modulo 4. This lets us set the heights on edges \(16,26,36,46,12,15\) to zero. I enumerated all \(4^8=65,536\) remaining edge-height assignments and all 6,426 projected 28-term multiplicity profiles, weighting each profile \(x\) by \(\prod_e\binom{3}{x_e}\). For 255 of the 256 low-bit assignments, a single parity mask \(D\) admitted both values of \(b\), ruling out every high-bit assignment. For the remaining low-bit assignment, the avoidance equations were inconsistent. The exact edge-only \(N_{28}\) ranged from **1,339,092 to 46,749,474**, with 16 normalized assignments attaining the minimum.

One minimizer has height 1 on edge \(25\) and 0 on all other edges. Add the four height-zero singletons with supports \(123,124,134,234\). Direct indexed group-ring coefficient extraction for this explicit length-46 sequence gives **\(N_4=0\) and \(N_{28}=140,749,644\)**. Thus the intended four-term obstruction holds, but it does not prevent a 28-term zero sum.
