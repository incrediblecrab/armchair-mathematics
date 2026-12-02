REPORT:

No counterexample was found at \((n,d)=(11,4)\). Of the **585 distinct oriented hosts** tested, only the unmodified, unflipped ball reached width \(\binom{11}{4}=330\). Across the 576 post-start tests, exact widths ranged from **125 to 314**. The smallest maximum matching after deformation had size \(248\); a counterexample required at most \(231\).

All four seeded walks completed 256 accepted moves. At move 16, every unflipped host had width 314; at move 256 their widths were 238, 238, 240, and 240, respectively. None of the eight nonzero XOR orientations exceeded 203 after deformation.

At every checkpoint, a direct recount confirmed that each of the 462 five-sets missed a trace. XOR preserves this property by permuting the traces on each five-set. For every width reported, an antichain of size \(562-|M|\) was extracted from the maximum matching \(M\) and checked for pairwise incomparability. These walks moved away from the threshold rather than toward it. They rule out a counterexample inside the tested hosts, not in other deformations or orientations.
