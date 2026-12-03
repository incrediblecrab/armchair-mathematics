{
  "action": "deepen",
  "reason": "An edge root already suffices for equality on the balanced four-partite graph. Test it before moving to triangle roots: the squared-norm certificate then needs only six vertex draws instead of eight.",
  "hypothesis": {
    "idea": "For every K₅-free graph of density δ≥9/16, an edge-averaged PSD witness Y built from the four adjacency patterns 00,01,10,11 can certify ‖A+Y‖_F²≤9n²/16.",
    "why": "On the balanced four-partite graph the pattern frequencies are (0,1,1,2)/4. Take a PSD kernel K invariant under swapping 01 and 10, with K(0,1,1,2)ᵀ=0 and frequency-weighted diagonal mean 3/4. The averaged Y has zero row sums and, by symmetry, equals 1[same part]−1/4 entrywise. These constraints give exact equality while leaving parameters to fit away from it.",
    "compute": "Replay the reported r=3 verifier if its coefficients are recoverable; the r=4 test does not depend on it. Fit K under the stated constraints, then seek a rational flag certificate for δ²(9/16−‖A+Y‖_F²/n²)≥0 on K₅-free six-vertex masks, using sampling with replacement and the density constraint. If a graph defeats the witness, compute its actual clique number and certify its positive eigenvalue sum before treating it as a counterexample."
  }
}
