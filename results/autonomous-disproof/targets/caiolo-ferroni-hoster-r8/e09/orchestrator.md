{
  "action": "deepen",
  "reason": "A concurrent triple narrowed the reported root gap in 47 of 51 comparisons. The next test is whether two concurrent triples sharing a plane narrow the same gap or different ones. None of the certified families answers that.",
  "hypothesis": {
    "idea": "Use the marked-branch construction on T=F_q³ with plane normals (e₁,e₂,e₁+e₂,e₃,e₁+e₃). The first four give exactly one concurrent triple; all five give two triples sharing ker(e₁). Use (e₁,e₂,e₃,e₁+e₂+e₃) as the four-plane control with no concurrent triple.",
    "why": "The shared plane is distinguished from every other mark. Varying its branch dimension separately tests whether the two incidences reinforce each other rather than assuming that a narrower gap implies a collision.",
    "compute": "Start at q=2,3,5 with one branch per mark and dimensions independently in {1,2,3}, up to arrangement symmetry. For a trace L of dimension l, put S={i:L⊆Dᵢ}. For K⊆S the number of m-dimensional upper traces contained in every Dᵢ indexed by K is the Gaussian binomial [3−rank(normals in K)−l choose m−l]_q. Subset Möbius inversion gives exact multiplicities for each containment signature. Combine these with the branch-extension counts in BH*=R. Test Γ by exact Sturm counts; for any deficit, report the field, normals, branch dimensions, expanded H*, and a square-free Sturm certificate for H* itself."
  }
}
