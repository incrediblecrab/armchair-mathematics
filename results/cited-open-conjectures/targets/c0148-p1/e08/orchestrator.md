{
  "action": "deepen",
  "reason": "Three-column inputs are the first width not covered by the paper’s two-column result. They reach arbitrarily many rows, and adding a column is cheaper than adding a row: on the Schur side it requires only the ordinary vertical Pieri rule.",
  "hypothesis": {
    "idea": "Test every μ=(3^r,2^s,1^t) with r≥1 and r+s+t≥4, starting at 12≤|μ|≤22. Include both rectangles and shapes with three distinct row lengths.",
    "why": "Delete the third column of height r to obtain ν. In e_r J_ν, every Macdonald output has width at most three. The only output with third-column height r is μ: all r added cells must lie in that column. Thus increasing r gives a triangular solve for every Schur coefficient, using two-column inputs as the base.",
    "compute": "Use generic vertical Macdonald Pieri, e_r J_ν=Σ_ρ ψ′_(ρ/ν)(c_ν/c_ρ)J_ρ, with c the hook product (1.1). On the Schur side sum over deletions of a vertical r-strip from λ. Subtract earlier outputs and divide by the target coefficient before specializing, so a zero pivot at t=q^(−d) loses no cases. First scan 1≤d≤2n, e≥5 and ℓ(λ)≥m*, retaining all dependencies. For any negative, report explicit μ, λ, d, degree and signed coefficient, and verify it independently from the Macdonald inner product."
  }
}
