{
  "action": "deepen",
  "reason": "On AG(3,2), a negative score at a≥4 requires failure of the 3/4 mass bound. LP duality turns that failure into a finite list of packing types and integral offsets, without assuming symmetry or bounding a. The single-plane packing recovers exactly the already-excluded gaps 0, 1, 2.",
  "hypothesis": {
    "idea": "Test whether the remaining packing obstructions can support V>0 and P<0 when every plane has height at most a−3.",
    "why": "Give each line or plane F a weight λ_F≥0 with point slacks s_p=1−Σ_{F∋p}λ_F≥0. Subtracting 3/4 from each point mass and applying LP duality, the floor fails exactly when some packing vertex satisfies 4(a−Σ_F λ_F h(F))<3Σ_p s_p. Ordinary empty-flag feasibility makes the left side nonnegative. Thus for a vertex of denominator q, the integer k=q(a−Σ_F λ_F h(F)) has a finite range independent of a.",
    "compute": "Enumerate packing vertices up to affine symmetry, including fractional vertices. For each allowed k, impose the exact offset equation and all interval constraints. Prune using k/q=Σ_p s_p μ_p+Σ_F λ_F(μ(F)−h(F)) for an empty-interval witness μ: every term is nonnegative, so k=0 forces exact equalities and small k bounds each slack separately. Test the surviving integral slices for V≥1 and P≤−1; verify any hit independently in Chow and K. Distinguish exhausted slices from those tested only through a height cutoff."
  }
}
