{
  "action": "deepen",
  "reason": "Four Alice settings admit a finite reduction that covers every number of Bob settings. Enumerating the candidate matrices first avoids solving a new LP for each choice of vectors and includes asymmetric matrices missed by the CHSH-face tests.",
  "hypothesis": {
    "idea": "A 4×m violation, if one exists, has a witness with at most eight Bob settings drawn from a fixed dictionary of twenty column directions.",
    "why": "Let R be the signed permutations of (0,0,1,1) and (1,1,1,1), modulo negation. Splitting any column h into rays of its sign chamber preserves |sᵀh| additively for every Alice sign s, while the triangle inequality can only increase the optimized projected score. Normalize β_C to one and form P = {λ ≥ 0 : Σ_r λ_r|sᵀr| ≤ 1 for each of the eight signs with s₁=1}. For fixed U,W, the score Σ_r λ_r‖WᵀUᵀr‖₂ is linear in λ, so a violating maximum occurs at a vertex of P, with at most eight nonzero weights.",
    "compute": "Enumerate the rational vertices of P up to signed row permutations. For each representative with at least four columns, set M[:,r]=λ_r r and maximize the projected score over four planar Alice angles and W=diag(cos θ,sin θ), 0≤θ≤π/4. Planar Alice vectors suffice by the extreme-Gram rank bound; optimal Bob vectors then lie in the at-most-two-dimensional image of Wᵀ. For any strict numerical gap, rationally parametrize nearby unit vectors on both sides and report M,U,V with the exact comparison ‖UᵀMV‖_F² > (max_{s:s₁=1} Σ_r λ_r|sᵀr|)². A numerical maximum of one is not an exclusion certificate."
  }
}
