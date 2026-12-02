{
  "action": "deepen",
  "reason": "A rank-5 counterexample must violate a specific flag inequality: the product of two single-cut Möbius sums must be smaller than the corresponding double-cut product. This gives a sharper search target than the discriminant alone, and proving the inequality would settle rank 5.",
  "hypothesis": {
    "idea": "Test whether W₁W₃ ≥ A W₁₃ for every rank-5 matroid. Here W_S sums, over flat chains with interior rank set S, the product of absolute Möbius numbers of successive intervals, including both endpoints; A=W_∅.",
    "why": "Put dᵢ=Wᵢ−A. Flag inclusion–exclusion gives B=d₁+d₂+d₃ and C=W₁₃−W₁−W₃+A. Thus B²−4AC=(d₁−d₃)²+d₂(2d₁+2d₃+d₂)+4(W₁W₃−A W₁₃). The dᵢ are nonnegative flag h-numbers. A negative Möbius defect is therefore necessary, but not sufficient, for a counterexample.",
    "compute": "First recover the defect exactly for the projective family whose ratio tends to 2. Then vary lines independently: start with PG(4,2) inside PG(4,4), and for each selected binary line add both nonbinary points of its extension. Search line toggles for negative defect, counting only flats spanned by retained points. If the defect turns negative, optimize the full discriminant and verify any strict failure by direct kernel inversion. If it stays nonnegative, pursue the equivalent inequality W₁₃/W₃ ≤ W₁/A: the left side is the weighted mean of the local single-cut ratios over rank-3 flats F, with weights |μ(0,F)μ(F,1)|."
  }
}
