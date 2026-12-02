{
  "action": "deepen",
  "reason": "At (g,p)=(21,7), the known bounds leave only 7 versus 8. The n=57 slice has just three admissible profiles, and testing them individually avoids cancellation in coefficient sums.",
  "hypothesis": {
    "idea": "One of ⟨τ₂⁵⁶τ₅⟩₂₁, ⟨τ₂⁵⁵τ₃τ₄⟩₂₁, or ⟨τ₂⁵⁴τ₃³⟩₂₁ has denominator divisible by 7⁸.",
    "why": "Dimension gives Σ(aᵢ−2)=3, so the three partitions of 3 exhaust this slice. The recursion factor 2g+n−1=98 makes it a targeted place to test for an extra factor of 7, not evidence that one survives reduction.",
    "compute": "Use exact KdV coefficients of ∂₀²F. For a target ⟨τ₂ᵐB⟩, extract ⟨τ₀²τ₂ᵐ⁺²B⟩ with all marking factorials restored. String and dilaton give a nonzero multiple of the target plus terms of smaller Σ(aᵢ−2), so solve in increasing excess from 0 to 3. Report 7⁸I mod 7 separately for each target I. For any nonzero residue, give the reduced fraction as the certificate; three zeros rule out only n=57."
  }
}
