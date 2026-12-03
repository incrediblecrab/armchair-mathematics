REPORT:

**No counterexample exists in affine \(\widetilde C_2\).** The exact Presburger failure query was UNSAT for every top \(w\), including nonspherical tops, with no bound on length, corank, or reflection-edge rise. By the coset reduction, this also excludes counterexamples for every finite \(W_J\) in this type. It does not settle the assertion in other types.

The computation used folded affine-\(A_3\) rank inequalities to test Bruhat order, but counted only **folded reflections** for degrees. In each of the four mirror directions, the admissible integer indices form an interval or the empty set. Their cardinalities give \(d_w(v)\); the computation checked \(d_w(w)=\ell(w)\) throughout. The rank formulas were certified on all 232 top sectors, not extrapolated from finite samples.

Up to inversion, there were 139 sectors. In 124, no zero-defect vertex lay below positivity. In the remaining 15, the solver removed every zero base having a positive upward reflection neighbor, then directly queried whether any remaining base \(x\) satisfied \(x\le z\) for a positive vertex \(z\le w\). **All 832 nontrivial orientation-pair queries were empty.**

An independent subword check through top length 30 covered 554,581 interval pairs. Of 1,468 zero bases below positivity, 1,432 had a positive cover; the other 36 first saw positivity at reflection rise three. Thus a covers-only search would give false witnesses.

For reproduction, turn 5 contains the self-contained generator and its portable gzip/base64 input. The uncompressed input SHA-256 is `7735e56d4854629ec7eadca0117a4239a1bcf7f0798aeb4b992de5bf5d762425`.
