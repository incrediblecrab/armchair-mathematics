[
  {
    "id": "H1",
    "idea": "Test duals of rank-three matroids with two long lines sharing a large parallel class. Start with lines {p}∪A and {p}∪B, with A and B disjoint and every other line a two-point line. Replace p by m parallel elements to obtain N; test M=N*.",
    "why": "The fractional failure in the log required more than one nearly full line. Two such lines are impossible in a simple near-pencil, but here both are actual flats: their sizes are m+|A| and m+|B|. The shared parallel pairs invalidate the simple line-budget argument. The question is whether their contribution to the flags restores root separation.",
    "compute": "Take (|A|,|B|)=(3,3),(3,5),(5,5) and m=4,8,12,16,20,24. Use r_M(S)=|S|−3+r_N(E\\S), collapsing the parallel class when evaluating r_N. Enumerate flats by the three occupancy counts. A flat of type v contains ∏ᵢ binom(vᵢ,uᵢ) subsets of type u, so Propositions 4.6–4.7 compute H* exactly with at most 900 occupancy types per instance.",
    "progress_signal": "For H*=(1+x)^(r−1)G(x/(1+x)²), compare the negative-root Sturm count of G/gcd(G,G') with its degree. A deficit certifies a nonreal zero because G has positive constant and nonnegative coefficients. Report the parameters, exact H*, and Sturm variations. Otherwise, common rational cuts across m would show that separation survives even when both long lines approach full size."
  },
  {
    "id": "H2",
    "idea": "Place one new point on independently selected hyperplanes of different internal geometries. Use the rank-seven truncation K of U(2,4)⊕U(3,4)⊕U(4,5), with blocks A,B,C. Select hyperplanes whose pairwise intersections have rank at most four.",
    "why": "Any subset of such hyperplanes, together with the top flat, is a modular cut and therefore defines a genuine extension. Relative to a free extension, only rank-six flats change. No rank-five flat lies in two selected hyperplanes, and a flag visits rank six at most once. Thus the changes to G add exactly, but unlike the spike relaxations, the summands come from hyperplanes with different lower intervals.",
    "compute": "Seed a pack with A∪C and B∪{c1,c2,c3}; append compatible rank-six flats in lexicographic order up to 12 or exhaustion. For each singleton extension compute Dᵢ=Gᵢ−G_free by flat recursion: adjoining the new point raises the old subset rank by one unless its closure is selected or spanning. Test every subset sum G_free+ΣDᵢ by its cubic discriminant.",
    "progress_signal": "A negative discriminant gives a candidate specified by the selected hyperplanes. Recompute its exact H* directly from the mixed extension's flags and report both polynomial and discriminant. For an exclusion, the minimum of sG(q) over all selections is exactly sG_free(q)+Σᵢ min(0,sDᵢ(q)); two rational cuts with the required strict signs certify the entire pack at once."
  },
  {
    "id": "H3",
    "idea": "Compare the triangle-boundary matroids of the same punctured complex in characteristics two and three. On vertices {∞,0,1,2,3,4}, let T consist of {∞,i,i+1} and {i,i+1,i+3} for i modulo five. Add a subset of the ten remaining triangles.",
    "why": "T triangulates the projective plane. Its ten boundary columns form one circuit over F₂ but are independent over F₃. Added triangles can complete tetrahedral circuits in both fields. This changes a global dependence while retaining local ones, giving a matched test of whether their interaction destroys root separation.",
    "compute": "Take every addition of three, four, or five triangles up to vertex permutations preserving T. For each field use columns e_jk−e_ik+e_ij for ordered vertices i<j<k. At most 15 columns give at most 32,768 subset ranks per representative. Extract flats by the one-element rank test, compute H* by Propositions 4.6–4.7, and use exact square-free Sturm counts rather than just discriminant signs.",
    "progress_signal": "A real-root count below the square-free degree of H* is decisive: report the field, added triangles, exact H*, and Sturm variations, with Theorem 4.9 as an independent flag check. If all pass, seek cuts common to both fields at each rank. Losing a common cut alone is not a counterexample; the evidence so far favors the conjecture."
  }
]
