{
  "action": "deepen",
  "reason": "Test the entire first uncovered boundary, λ=(10+L,9,ν) for every integer L≥0, rather than sampling extension lengths. One matrix recurrence computes the exact linear coefficients for all inner shapes and tails at once.",
  "hypothesis": {
    "idea": "Represent H(L)=[t]F(t) as a moment. Let Z be the inclusion matrix on strict partitions with largest part at most 9, and let T[α,β]=1 when β is α with its first part deleted (empty maps to empty). Set A₀=T and Aᵣ₊₁=Aᵣ−ZAᵣZ⁻¹. For τ=(9,ν) and μ₁≤9, the proposed formula is H(L)=Σᵣ Aᵣ[μ,τ] r!/((L+1)⋯(L+r+1)). The sum terminates because conjugation by Z is unipotent.",
    "why": "Split each strict chain at the step that first adds (1,10). The crossing matrix is TZ. With i steps before and j after the crossing, the signed extension weight is the integral from 0 to 1 of xᴸ(−1)ⁱ⁺ʲ binom(i+j,i)(1−x)ⁱxʲ. Summing gives a matrix polynomial Q satisfying (1−x)ZQ+xQZ=TZ. Expanding Q in powers of 1−x gives exactly the recurrence for Aᵣ.",
    "compute": "Cross-check the recurrence against direct chain counts on small cores, then run it at boundary 9. For each connected interval, the first nonzero Aᵣ gives the eventual sign. Clear the positive denominator and use exact real-root isolation to inspect integer L in every negative range; a negative numerator coefficient alone is not a hit. For any hit, independently recover all strict-chain counts Cₖ for the explicit extended shape and report the negative integer Σₖ(−1)ᵏ⁻¹(D/k)Cₖ with D=lcm(1,…,|λ/μ|)."
  }
}
