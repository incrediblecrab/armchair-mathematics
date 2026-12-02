{
  "action": "deepen",
  "reason": "The remaining exceptional parabolic actions can be tested without subgroup class fusions. Their permutation characters count fixed cosets on every class, including mixed semisimple–unipotent classes.",
  "hypothesis": {
    "idea": "Test every maximal parabolic of F₄(2) using its principal-series permutation character, then apply the same calculation to ²E₆(2).",
    "why": "For a standard parabolic P_J, the multiplicity of the principal-series character χ_ρ in the coset action is dim(ρ^{W_J}), where ρ runs over irreducibles of the relative Weyl group. This determines the permutation character from a small Weyl-group calculation and the ordinary character table of G.",
    "compute": "For each maximal J, form π_J = Σρ dim(ρ^{W_J})χ_ρ and compute δ = Σ_{C:π_J(C)=0} 1/|C_G(c)| exactly. Check π_J(1) = [G:P_J]. If table labels are ambiguous, retain all compatible assignments: all clearing 89/325 certifies exclusion, but a value below it requires verifying the actual assignment. For any failure, give J, the degree, and the zero classes with their centralizer orders."
  }
}
