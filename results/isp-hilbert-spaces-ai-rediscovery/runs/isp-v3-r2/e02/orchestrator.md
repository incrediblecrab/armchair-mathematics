{
  "action": "deepen",
  "reason": "The compiled lemma extracts a witness but does not produce a gap. Cyclic finite compressions offer a new source of exact orthogonality; the question is whether it survives the limit.",
  "direction": "P",
  "hypothesis": {
    "idea": "For the cyclic Hessenberg compressions Tₙ, seek invariant subspaces Mₙ along a subsequence with unit vectors xₙ ∈ Mₙ converging in norm and unit vectors yₙ ∈ Mₙᗮ having a fixed coordinate bounded away from zero in modulus.",
    "why": "After weak subsequence extraction, yₙ ⇀ y ≠ 0. For each fixed k, Tₙᵏxₙ → Tᵏx in norm, so ⟨Tᵏx,y⟩ = 0. The closed orbit of the unit limit x is then nonzero and proper. Only one side needs norm compactness.",
    "compute": "Each Tₙ is cyclic, so its invariant subspaces are exactly ran d(Tₙ) for monic divisors d of its characteristic polynomial. Seek divisor choices giving uniform squared-tail decay for xₙ and a fixed j with infₙ ‖proj_{Mₙᗮ} eⱼ‖ > 0. Neither estimate follows from finite-dimensional invariance alone."
  }
}
