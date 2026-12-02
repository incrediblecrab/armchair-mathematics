REPORT:

No counterexample. In all **3,662 generic labelings**, the fixed vertex \((2,3)\) won red exactly **4** times over 10 black-then-white sweeps. Every generic labeling gave **60** red mutations on the cover and **32** on the fold, satisfying \(2\cdot32=60+4\).

The 2,000 paired trials (seed `18031`) produced 1,828 generic labelings on the \(m-1\) side and 1,834 on the \(m+1\) side; the other 338 labelings had ties and were discarded. An independent weighted-quotient replay matched every signed difference and state on the cover after lifting. Every generic folded state first returned at sweep 5; the counts include all 10 sweeps.

For an exact example, take first row \((-48,44,p_3,14,-6)\), middle row \((9,21,40,21,9)\), and last row the reverse of the first. With \(p_3=20\), the fixed vertex’s first five \(\Gamma-\Delta\) differences were \((-2,-22,22,-20,2)\); with \(p_3=22\), they were \((2,-26,26,-20,-2)\). Each sequence repeated in sweeps 6–10, and the minimum absolute difference across all mutations was 1 in both trials. Crossing the wall moved a red win from sweep 5 to sweep 1 rather than changing the total. The experiment supports the four-win hypothesis, not a disproof of the conjecture.
