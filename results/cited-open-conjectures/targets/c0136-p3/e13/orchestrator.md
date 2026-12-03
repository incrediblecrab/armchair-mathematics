{
  "action": "deepen",
  "reason": "The evidence favors Liu–Xu, but genus 24 is the first unresolved genus at 5. The bounds through genus 23 make one reduced scan decisive for excess; the previous profile tests did not cover it.",
  "hypothesis": {
    "idea": "Test whether ν₅(D₂₄)=12, using ⟨τ₂¹²τ₅₈⟩₂₄ as a candidate attaining the bound.",
    "why": "By the shortest-excess reduction, if any tuple exceeds 12, one does so with n≡3 mod 5. The proposed equality witness has ν₅(C)=30, so it attains 12 exactly when its normalized numerator has valuation 18.",
    "compute": "Enumerate partitions of 69 of lengths 3,8,…,68, retaining parts 1 and setting aᵢ=partᵢ+1. For each labelled integral I compute N=CI by normalized DVV, with C=24²⁴·24!·∏(2aᵢ+1)!!. For k=ν₅(C)−12>0, test N mod 5ᵏ; k≤61. Any nonzero residue certifies excess: report the tuple, k, and residue. If all vanish, the upper bound is proved. Test the witness modulo 5¹⁹ for a nonzero multiple of 5¹⁸; if it misses and no other tuple has attained 12, check the remaining lengths before claiming a deficit."
  }
}
