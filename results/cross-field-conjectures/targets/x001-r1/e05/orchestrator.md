{
  "action": "deepen",
  "reason": "Six Alice settings are the first that permit an extreme rank-three Gram matrix. The earlier six-row tests used unspecified vectors at two fixed tilts; a symmetry reduction makes it practical to search a four-parameter family against arbitrary Bob settings.",
  "hypothesis": {
    "idea": "Take Alice's six rows to be e₁, e₂ and (a, ±b, ±c) with independent signs, where a,b,c>0 and a²+b²+c²=1. Search with W=diag(d₁,d₂,d₃), dᵢ>0 and Σdᵢ²=1. A third singular direction may give a strict gain near a planar CHSH equality.",
    "why": "These six outer products span all symmetric 3×3 matrices: sign averages isolate the three off-diagonal entries, and the orbit average together with the two axes spans the diagonal entries. The search therefore tests genuinely extreme rank-three configurations. Flipping coordinates 2 and 3 preserves the configuration up to row signs and permutations and commutes with W, so averaging the ray LP over these four symmetries loses nothing.",
    "compute": "Generate the 3254 six-row rays from the seven types in the log and group them into symmetry orbits O. Use total orbit weights L_O: maximize Σ_O L_O‖W Uᵀh_O‖₂ subject to Σ_O L_O avg_{h∈O}|sᵀh|≤1 for each Alice sign orbit. Search both the interior and near c,d₃=0, varying them independently; retain the best distinct LP vertices and optimize their scores over all four parameters. For any score above 1, move to nearby rational unit triples preserving the gap, expand each orbit into columns (L_O/|O|)h, and take Bob's vectors parallel to W Uᵀh on nonzero terms. Enumerate all 32 Alice sign scores modulo negation and compute the full Frobenius norm squared exactly before claiming a violation."
  }
}
