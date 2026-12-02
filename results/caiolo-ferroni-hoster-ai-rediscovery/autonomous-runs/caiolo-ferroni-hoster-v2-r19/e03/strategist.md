[
  {
    "idea": "Relax circuit-hyperplanes in binary spikes. For r=9 through 13, take legs {e_i,e_i+u} in F₂^r, where u is the all-ones vector. Relax the first t transversals in lexicographic order among those choosing an odd number of shifted columns, for 0≤t≤2^(r−1).",
    "why": "Every odd transversal is a circuit-hyperplane. Relaxing it changes the hyperplane layer while preserving the four-circuit on every pair of legs. The entire family therefore stays outside the paving exclusion.",
    "compute": "Compute H₀ by QH*=R, grouping proper flats by type: partial transversals of size ≤r−2, nonempty unions of ≤r−2 legs, and odd transversals. Each relaxation replaces one U(r−1,r) hyperplane by r Boolean hyperplanes and leaves the truncation fixed. Thus H_t=H₀+t[rF*_{U(r−1,r−1)}−F*_{U(r−1,r)}], with F* given by Proposition 6.9.",
    "progress_signal": "A common interlacer for the two endpoint gamma polynomials excludes every t at that rank. Otherwise scan integer t. Report a hit only with (r,t), Γ_t, and Sturm variations satisfying V(−∞)−V(0)<deg D for D=Γ_t/gcd(Γ_t,Γ_t′)."
  },
  {
    "idea": "Take matroid duals of Fano planes with three points replaced by parallel classes of sizes a,b,c. Compare the placements (e₁,e₂,e₁+e₂) and (e₁,e₂,e₃), leaving the other four points single. Test 2≤a≤b≤c≤4 with a+b+c≥8.",
    "why": "This compares duals of identical rank and multiplicity profile. In the collinear placement the four light points form a circuit of the dual; in the triangle placement every dual circuit contains a heavy class and has size at least five. The pure-projective result does not compare these lattices.",
    "compute": "Encode F by the seven class counts cᵢ in its complement C. Its dual rank is |F|−3+rank₂(supp C); F is flat exactly when deleting any one copy from C preserves that binary rank. In QH*=R, an upper flat with complement counts dᵢ≤cᵢ has multiplicity ∏ᵢ binom(cᵢ,dᵢ). There are at most 2,000 count vectors per instance, at dual ranks 9–13.",
    "progress_signal": "At fixed (a,b,c), compare the closest relative gamma-root gaps using rational isolating intervals. A gap that narrows in only one placement identifies which incidence pattern to amplify. A counterexample requires the placement, multiplicities, exact Γ, and a squarefree Sturm deficit—not merely a small gap."
  },
  {
    "idea": "Test generic planar rigidity matroids of two braced cliques. Take K₄ on {0,1,2,3} and K₄ on {0,4,5,6}; add one to four braces from {1,2,3}×{4,5,6}, modulo permutations within the triples and interchange of the cliques.",
    "why": "One brace locks the hinge at vertex 0, so every test graph has rigidity rank 11. Three braces forming a star create a ten-edge rank-seven K₅ flat; three forming a matching do not. This changes where dependencies concentrate without changing rank or edge count, and tests rigidity rather than the cycle matroid.",
    "compute": "Use Laman sparsity, not sampled coordinates: an edge mask A is independent iff |A[W]|≤2|W|−3 for every vertex subset W of size at least two. Obtain all ranks by taking the maximum independent-submask size, extract flats, and solve QH*=R. Even the four-brace graphs have only 2^16 edge masks.",
    "progress_signal": "Compare the three-brace star and matching first, then test each inequivalent fourth-brace addition for a squarefree Sturm deficit. For a hit, give the labeled brace list, Γ and Sturm variations, and independently recompute H* by the Möbius chain formula of Theorem 4.1."
  }
]
