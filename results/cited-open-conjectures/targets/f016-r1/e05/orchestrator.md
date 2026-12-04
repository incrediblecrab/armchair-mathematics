{
  "action": "extremes",
  "reason": "The last search varied the polytope while testing only nine linear characters. Cartesian powers give a different test: a character can be nontrivial on every factor, yet its multiplicity can be computed without enumerating the product group or the lattice points of the product polytope.",
  "hypothesis": {
    "idea": "At N=3, test P=Q^r under G=K^r for r≥2, where K is the order-27 Heisenberg group acting on X=F₃² as in the log and Q is the standard simplex on X in the affine lattice ∑u_x=1. Look for a negative multiplicity of an external tensor product of irreducibles, starting with linear characters absent from C[X].",
    "why": "Unlike a join, a Cartesian product forces every factor to use the same dilation m. Thus effectiveness for one simplex does not give a product of effective numerators. The exponent stays 3 as r grows, and the absence of a character from C[X] selects a sector where large identity counts need not translate into large multiplicities.",
    "compute": "Set D_g(z)=det(I−gz | C[X]) and A_{χ,m}(z)=Σ_{g∈K} conjugate(χ(g))D_g(z)[x^m](1/D_g(x))/27. For χ₁⊠⋯⊠χᵣ the exact multiplicity at q^k is [q^k](1−q³)^(1−r)Σ_{m=0}^k q^m∏ᵢ A_{χᵢ,m}(q³): fixed counts multiply, while homogenization retains one common height rather than r heights. Test every character tuple up to permutation for r=2,3, merging identical A profiles; then increase r using repeated profiles. Check 4≤k≤24r−6, the reciprocity bound from dimension 8r and codegree 9. Reconstruct any negative result independently from product conjugacy classes."
  }
}
