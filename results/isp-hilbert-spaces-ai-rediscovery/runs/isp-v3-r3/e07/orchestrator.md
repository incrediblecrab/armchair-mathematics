{
  "action": "deepen",
  "reason": "The bilateral trajectory hypothesis can fail. A one-sided shift model exists for every operator after rescaling, so this route gives an exact reduction rather than another sufficient condition.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that P is equivalent to this statement for one fixed operator: every minimal nonzero closed invariant subspace M of the backward shift B on ℓ²(ℕ; ℓ²(ℕ; ℂ)) with ‖B|M‖ ≤ 1/2 is an eigenline. Minimality is among nonzero closed B-invariant subspaces contained in M.",
    "why": "For any admissible T, identify H with ℓ²(ℕ; ℂ) and rescale T to S with ‖S‖ ≤ 1/2 without changing its invariant subspaces. The map Jx = (Sⁿx)ₙ intertwines S and B. Zeroth-coordinate evaluation is its bounded inverse on its range, so J transports the entire closed invariant-subspace lattice, not just individual cyclic vectors.",
    "compute": "First formalize ‖x‖² ≤ ‖Jx‖² ≤ (4/3)‖x‖² and ‖BJx‖ ≤ ‖Jx‖/2. Use completeness to close the range and transport minimality. For the reverse implication, P excludes infinite-dimensional minimal M, and a finite-dimensional complex restriction has an eigenline. The remaining substantive target is to rule out an infinite-dimensional minimal M for this fixed shift; the embedding alone does not do so."
  }
}
