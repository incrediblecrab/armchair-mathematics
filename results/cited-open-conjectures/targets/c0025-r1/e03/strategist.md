[
  {
    "idea": "Test the simple Tits group on cosets of PSL₃(3):2 and PSL₂(25), of degrees 1600 and 2304 respectively.",
    "why": "Both stabilizers contain a Sylow 13-subgroup, so every element of order 13 fixes a coset. Every such element is a derangement in the degree-2925 equality action. The question is whether this gain outweighs the classes lost by changing stabilizers.",
    "compute": "Use the two primitive permutation representations in GAP. For each, take H = Stabilizer(G,1) and enumerate only H (11232 or 7800 elements). Tabulate n_f, the number of h with f = d − NrMovedPoints(h). The exact derangement count is D = 17971200 − d·Σ_f n_f/f.",
    "progress_signal": "The equality action has exactly 4921344 derangements. A histogram giving D < 4921344 certifies a counterexample; D ≥ 4921344 excludes that action."
  },
  {
    "idea": "Test the Lyons and Thompson simple groups, Ly and Th, acting by conjugation on their involutions.",
    "why": "Each group has a single conjugacy class of involutions. Thus g fixes a point exactly when C_G(g) has even order: an involution in the centralizer is itself a fixed point. This covers all even-order elements and also some odd-order elements, without a subgroup fusion calculation.",
    "compute": "For each GAP character table, verify that exactly one class has element order 2. Read its full list of class centralizer orders c_i and compute δ = Σ_{i: c_i odd} 1/c_i. Use centralizer parity, not element-order parity.",
    "progress_signal": "The odd-centralizer class labels and their centralizer orders give a complete certificate. A sum strictly below 89/325 refutes the bound; otherwise the same list excludes the action exactly."
  },
  {
    "idea": "Test Sp₂ₘ(2), for m = 3, 4, 5, on each of its two orbits of quadratic forms polarizing the standard symplectic form B.",
    "why": "Every symplectic element fixes some quadratic refinement, but it need not fix one of each Arf type. This makes a high fixed-point proportion possible on one orbit; pooling the two orbits would give a misleading zero derangement count for an intransitive action.",
    "compute": "Use natural-module conjugacy-class representatives and sizes in Magma. Write Q₀(x,y) = x·y and Q_a(v) = Q₀(v) + B(a,v). For each representative g, test Q_a(ge) = Q_a(e) on basis vectors e for each of the at most 1024 choices of a. This suffices because the difference is linear. Record the fixed counts F₀ and F₁ separately by Arf type Q₀(a).",
    "progress_signal": "For each type t, verify Σ_C |C|F_t(C) = |G|, then sum |C| over classes with F_t(C) = 0 to get D_t. Report the rank, type and zero-class list if 325D_t < 89|G|; otherwise the six exact ratios exclude the tested range."
  }
]
