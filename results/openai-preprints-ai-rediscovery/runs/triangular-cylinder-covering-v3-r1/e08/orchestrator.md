{
  "action": "deepen",
  "direction": "bound",
  "reason": "Test whether the fractional deficit can survive a small one-fold perturbation of a tetrahedral equality cover. The four corner regions give an exact identity coupling edge-base decisions in distant slices, without assuming rectangular bases or synchronized motion.",
  "hypothesis": {
    "idea": "On the regular tetrahedron, allow arbitrary measurable bases in all six edge directions and additional oblique cylinders of total price δ. Try to prove that, for sufficiently small δ, the edge cylinders cannot save more than δ relative to the opposite-edge equality cover.",
    "why": "Write Fᵢⱼ for the binary base decision of the edge axis fixing barycentric coordinates i,j. At the corner where the fourth coordinate exceeds 1/2, put Eᵢⱼₖ = Fᵢⱼ + Fᵢₖ + Fⱼₖ − 1. Vary coordinate i between two values, using the same auxiliary j,k,l coordinates in three corner tests. Then 2ΔᵢFᵢⱼ = ΔᵢEᵢⱼₖ + ΔᵢEᵢⱼₗ − ΔᵢEᵢₖₗ. With zero defects this forces constant decisions on each eligible base triangle; binarity then forces one opposite-edge matching. With defects it identifies exactly which corner tests must pay for a switch.",
    "compute": "Integrate the finite-difference identity over admissible auxiliary coordinates, retaining the weights as i+j approaches 1/2. Charge positive defects to overlap and negative defects to oblique coverage or inefficient edge fibers using the known simplex density. Optimize the resulting edge saving per unit oblique price; distinguish a loss in the estimate from a genuine one-fold saving by reconstructing the binary bases for any proposed counterexample."
  }
}
