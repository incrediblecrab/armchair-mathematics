{
  "action": "deepen",
  "reason": "At (g,p)=(50,5), any counterexample needs at least three insertions above 2. The first untested layer has exactly 83,796 profiles. Testing the whole layer avoids assuming that two of those insertions must be τ₃.",
  "hypothesis": {
    "idea": "Some F=⟨τ₂ᵐτₐτ_bτ_c⟩₅₀ with 3≤a≤b≤c has denominator divisible by 5²⁶.",
    "why": "The conjectured exponent is 25 and ν₅(T₁₀₀)=31. Thus the integer X=T₁₀₀F is nonzero modulo 5⁶ if and only if F disproves the conjecture. This tests each profile without cancellation between profiles.",
    "compute": "Reuse exact KdV, string, and dilaton recursion. Start with a=b=3, then exhaust 3≤a≤50, a≤b≤⌊(150−a)/2⌋, 0≤m≤150−a−2b, setting c=150−a−b−m. For the first nonzero X mod 15625, report the profile, exact reduced F, and denominator valuation. If all residues vanish, report the profile count and minimum ν₅(X); that excludes this layer, not the whole genus."
  }
}
