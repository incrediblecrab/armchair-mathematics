{
  "action": "deepen",
  "reason": "The 36 affine C₂ bases whose first positive neighbor occurs at rise three are verified near misses. Splitting one generator gives a targeted way to disrupt those specific neighbors without imposing a cutoff on which reflections can detect positivity.",
  "hypothesis": {
    "idea": "Use the rank-four crystallographic Coxeter group with center b and commuting leaves a,c,d, each joined to b by a bond of order 4. Fold d onto c, fixing a,b,c. Test length-preserving lifts of the affine C₂ near-miss tops that use both c and d.",
    "why": "Every lifted word projecting to a reduced word is reduced: projection cannot increase length. But a braid bcbc=cbcb need not survive when its two c occurrences receive different lifts. This can change the rise-three detectors while preserving subwords responsible for positivity elsewhere; neither effect should be assumed.",
    "compute": "Recover the 36 bases through top length 30 and process their distinct tops shortest first. Enumerate lifts over all reduced expressions by recursion on right descents, branching to c or d above c and deduplicating group elements. For each mixed lift, compute the full lower interval and all reflection degrees. Independently propagate positivity down covers, then test every zero below positivity against all upward reflection neighbors. Certify any failure with reduced words for x,w,z, exact d_w(z)>ℓ(w), and the complete upward-neighbor list at x with d_w(x)=d_w(tx)=ℓ(w) throughout."
  }
}
