{
  "action": "swarm",
  "reason": "A strict counterexample persists under small basis perturbations, so after rational approximation and scaling it has an integer basis. Exact integer search can therefore find a genuine witness; failure over a finite range would not prove the conjecture.",
  "hypothesis": {
    "idea": "Search first for an index-39 lattice with primal systole 6 and scaled dual systole 20. This pair would give 120/39 = 40/13 > 3. Index 41 with systoles 6 and 21 is a second target.",
    "why": "For index p, write u = λ(Λ) and v = λ(pΛ*). The octahedron lattice-packing density bound 18/19 gives 19u³ ≤ 108p and 19v³ ≤ 108p². Both target pairs pass these filters, and the exact violation test is simply uv > 3p.",
    "compute": "In parallel: enumerate cyclic kernels Λ = {x : c·x = 0 mod p}; exhaust general Hermite normal forms in increasing index, pruning impossible integer systole pairs; and search real bases numerically for strict candidates to rationalize. For a cyclic kernel of index p, certify v exactly as min(p, min_{1≤t<p} Σ_i dist(tc_i,pℤ)). Certify u by exhibiting a kernel vector of norm u and excluding every nonzero integer vector of smaller norm. Return the basis or congruence and both exact certificates for any hit."
  }
}
