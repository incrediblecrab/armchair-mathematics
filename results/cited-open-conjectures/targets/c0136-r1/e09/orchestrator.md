{
  "action": "deepen",
  "reason": "At (g,p)=(50,5), search across layers rather than advancing one layer at a time. Allowing arbitrary multiplicities of τ₃ and τ₄ and one exceptional insertion includes the proposed τ₃³ slice and reaches profiles with 73 exponents above 2.",
  "hypothesis": {
    "idea": "Test whether ν₅(I)≤−26 for a genus-50 profile with at most one exponent greater than 4.",
    "why": "This family contains the sharp witness ⟨τ₂²⁴τ₃²τ₁₂₀⟩₅₀, but also tests whether its exponent 25 can be exceeded when many τ₂ insertions are replaced by τ₃ or τ₄. The dimension constraint leaves only three free multiplicities.",
    "compute": "Enumerate I=⟨τ₂ᵐτ₃ʳτ₄ˢτ_d⟩₅₀ with m,r,s≥0 and d=148−m−2r−3s≥5, plus profiles without τ_d satisfying m+2r+3s=147. Skip previously settled profiles after reproducing 5²⁵⟨τ₂²⁴τ₃²τ₁₂₀⟩₅₀≡4 mod 5 as a check. Use exact KdV recursion to test T₁₀₀I modulo 15,625. For any nonzero residue, give the explicit profile and verify its reduced denominator valuation independently; all-zero residues exclude only this family."
  }
}
