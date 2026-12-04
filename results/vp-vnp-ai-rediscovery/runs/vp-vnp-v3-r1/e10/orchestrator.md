{
  "action": "deepen",
  "reason": "Close the unverified bridge from `Computes` to the simple-fiber bound. This would establish an unrestricted lower bound over every field: a linear profile is impossible, though the benchmark does not decide P.",
  "direction": "bound",
  "hypothesis": {
    "idea": "From an s-gate circuit for ∑ᵢ yᵢxᵢⁿ, construct one circuit with at most 3s multiplications and simultaneous outputs xᵢⁿ. Evaluate gate values at y=0, then propagate adjoints backward from the selected output.",
    "why": "The coefficient of ε after substituting yᵢ=εzᵢ with ε²=0 is ∑ᵢ zᵢxᵢⁿ. Reverse propagation preserves this linear form. Each original multiplication needs at most two backward multiplications; repeated operands and repeated input leaves require only addition.",
    "compute": "Formalize the linear-form invariant for the actual `Computes` gate list, including outputs before the last gate. Encode each multiplication as one triangular affine-product equation. For n=2^k and k≥1, apply the simple-fiber bound to xᵢⁿ=1 outside characteristic two and xᵢⁿ=xᵢ in characteristic two. Combine with the verifier to derive 3W_F(16n)≥nk, then clean-build the complete dependency chain and audit its axioms."
  }
}
