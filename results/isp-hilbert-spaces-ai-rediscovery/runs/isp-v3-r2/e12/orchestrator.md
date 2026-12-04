{
  "action": "deepen",
  "reason": "Look for a proper invariant subspace of the ternary model as the closure of the range of a single operator commuting with W. Unlike the two-vector moment repair, this requires only one witness to survive a weak limit. Success would settle the model, not `answer_P`.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Set D_j = W^(3^j)/Δ_(3^j) and A = ∑ c_j D_j. Seek summable coefficients with A ≠ 0 and ker(A*) ≠ {0}. Start with c₀ = 1 and c_j = 2^(−j−1) for j ≥ 1: the tail has norm at most 1/2, so A ≠ 0.",
    "why": "Every finite truncation has dense range by polynomial stripping, but that argument need not pass to A. Dividing the jth term by W multiplies its norm by Δ_(3^j−1)/Δ_(3^j) = 2^(3^j), so even for the proposed geometric coefficients the divided terms do not tend to zero.",
    "compute": "Write A_N = ∑_{j≤N} c_j D_j. Use the three-digit block form to eliminate the first digit in the adjoint equation: the deeper terms act identically on all three residue blocks, and D₀³ acts on the tail alone. Track the full residual, including the wrap term. The decisive estimate is unit vectors y_N with ‖A_N* y_N‖ → 0 and |⟨e,y_N⟩| ≥ δ > 0 for one fixed cylinder e. Norm convergence A_N → A then gives a nonzero weak cluster point in ker(A*); small singular values without the fixed overlap do not suffice."
  }
}
