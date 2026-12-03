{
  "action": "deepen",
  "reason": "The six-row result leaves every longer target untested. A Schur-basis recurrence removes the row cutoff and reuses the same matrix for every packed shape of a given size and h, so the next test can cover whole classes rather than one more length.",
  "hypothesis": {
    "idea": "Test whether positivity survives across the entire dominance interval below (5,5,4,2,2) at h=2, then below (8,8,6,3,3) at h=3, using the stable first Macdonald operator.",
    "why": "Its Schur matrix is K_{λν}=Σ_{κ⊆λ∩ν} s_{ν/κ}[q−1] s_{λ/κ}[1−q^h], with plethystic alphabets. The entries are exact polynomials: for r>0 the complete functions on those alphabets are q^(r−1)(q−1) and 1−q^h, respectively. Packed dominance guarantees a nonzero eigenvalue gap at every strictly lower target.",
    "compute": "Set E_λ=1+(1−q^h)Σ_i q^(h(i−1))(q^λᵢ−1). Seed f_ρ=q^Aρ∏[b]_q and descend by dominance via (E_ρ−E_λ)f_λ=Σ_{λ<ν≤ρ}K_{λν}f_ν, checking exact division. First reproduce [q^50]f_(3⁶)=53,217,115,940, then inspect every target in h≤d≤⌊D/2⌋. Reuse the size-18 matrix for the other h=2 packed shapes before the size-28 run. If a negative appears, give (ρ,h,λ,d) and independently verify that coefficient by the finite-variable alternant equation."
  }
}
