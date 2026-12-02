{
  "action": "deepen",
  "reason": "At (g,p)=(50,5), testing one fixed insertion at a time is unnecessary: the same KdV recurrence can test all 5,256 profiles with exactly two exponents above 2. This includes the proposed τ₄ family and the completed τ₃ family as a cross-check.",
  "hypothesis": {
    "idea": "Two intermediate exponents may give denominator exponent at least 26 even though fixing the smaller exponent at 3 never does.",
    "why": "Write F(m,a,b)=⟨τ₂ᵐτₐτ_b⟩₅₀. Apply KdV with an extra τ₀ and with b raised to b+1. On the string side, lowering b+1 gives the target; lowering a gives F(m,a−1,b+1); lowering a 2 gives a dilaton term with fewer copies of τ₂. Thus each genus can be filled in increasing (m,a), starting from the known one-large-insertion boundary at a=2.",
    "compute": "Enumerate 3≤a≤74 and 0≤m≤149−2a, setting b=149−m−a by dimension. Use exact rational arithmetic and test 5³¹F(m,a,b) mod 5⁶. For any nonzero residue, independently recompute that profile by labeled DVV and report the reduced fraction and its 5-adic valuation. If all residues vanish, exclude this entire layer, not the genus."
  }
}
