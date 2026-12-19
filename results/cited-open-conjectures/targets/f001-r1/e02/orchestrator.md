{
  "action": "deepen",
  "reason": "The rank-7 tests leave most exponent vectors and degrees untouched. A complete search there can test all of them at once, without assuming that a negative coefficient lies near either boundary.",
  "hypothesis": {
    "idea": "A negative monomial coefficient may first appear at an untested interior weight for a rank-7 staircase or a small gap perturbation.",
    "why": "Only degrees with a negative Schur coefficient can fail. The alternant identifies those degrees exactly, making a full monomial search more targeted than sampling additional boundary profiles.",
    "compute": "Take n=7, λ₇=0, and all 64 gap words in {2,3}⁶, starting with the staircase. Compute ∏_{i<j}(x_i+t x_j) once and straighten its exponent vectors after adding each λ. Let S_α=[s_α]P and C_α=[x^α]P, both polynomials in t. In degrees with any negative Schur coefficient, compute every dominant C_α in descending dominance order by C_α=S_α−Σ_{w≠id}sgn(w) C_sort(α+ρ−wρ), obtained by extracting [x^{α+ρ}] from ΔP. Sort decreasingly; discard negative entries and targets not dominated by λ. Every surviving dependency strictly dominates α. Verify any negative entry independently by Hall–Littlewood branching; otherwise report exactly which gap words were exhausted."
  }
}
