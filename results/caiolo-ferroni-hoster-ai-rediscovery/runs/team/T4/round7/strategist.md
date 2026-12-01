[
  {
    "id": "H1",
    "idea": "Give the polar-core experiment a larger perturbation: put h of the n new points on one rank-6 hyperplane. Test M = Tr₇(Q₇(q) ⊕ U₆,ₕ ⊕ Bₙ₋ₕ), where Q₇(q) is the logged polar matroid and Bⱼ is the free matroid on j points.",
    "why": "This lowers the constant coefficient by binom(h−1,6). By contrast, tightening seven-element bases on those same h points can lower it by at most binom(h,6)/7, since no six-set can be used twice. The single hyperplane can therefore remove nearly the entire contribution from six-sets of new points, potentially reaching a root collision that the sparse packing cannot.",
    "compute": "Let P = Tr₇(Q₇(q) ⊕ Bₙ). Exactly binom(h,6) Boolean coatoms are replaced by one U₆,ₕ coatom; all lower ranks are unchanged. Propositions 4.6–4.7 thus give H*_M = H*_P − binom(h,6)F*_{B₆} + F*_{U₆,ₕ}. For q = 25, 49, 125, compute H*_P from product flats at n = 0,…,6 and interpolate in n: each proper-flat type using j new points has multiplicity proportional to binom(n,j), with j ≤ 6. Form the cubic gamma discriminant on h = n, n−1, n−7 and on (n,h) = (8m,7m), (2m,m). Isolate its sign intervals exactly for h ≥ 7.",
    "progress_signal": "A negative discriminant interval containing an admissible integer gives an explicit M; report its expanded H* and exact discriminant. If none exists, resolving any discriminant zeros separately can exclude whole infinite parameter rays, rather than just sampled sizes."
  },
  {
    "id": "H2",
    "idea": "Alternate dense cone extensions and coloops at different ranks. Start with the binary rank-3 cycle matroid of K₄ and apply four operations. A dense step C_s replaces each point v by all (v,a), a ∈ F_s, and adds the apex (0,1); C₁ means adjoining a coloop. Use words over {1,4,Q}, with Q = 4ᵐ and every 4-step preceding every Q-step.",
    "why": "Moving a dense step past a coloop changes which ranks of a flag receive the large multiplicities. In particular, a rank-k flat has sᵏ lifts avoiding the apex but just one lift containing it. This changes several gamma coefficients together without relaxing a coatom. The field ordering makes every tested word an actual rank-7 representation.",
    "compute": "Propagate flat containment counts symbolically. Over a base flat V there is a conical flat of rank rk(V)+1 and there are transverse flats of rank rk(V), given by graphs of linear functionals. For each U ≤ V, a fixed transverse lift of V contains one transverse lift of U and no conical lift; the conical lift of V contains all s^rk(U) transverse lifts and the conical lift of U. The same counts hold at s=1. Apply Propositions 4.6–4.7 to these small tables, form each cubic gamma discriminant in Q, and isolate its negative intervals before checking for powers of four.",
    "progress_signal": "A negative interval counts only if it contains Q = 4ᵐ for an integer m ≥ 1; the word, m, expanded H*, and discriminant then certify the example. Conversely, exact sign isolation can settle every field extension for a word at once."
  },
  {
    "id": "H3",
    "idea": "Test duals of planar rigidity matroids of two braced rigid pieces. Take two copies of K₄ sharing exactly one vertex and add four or five distinct braces between their two sets of three nonshared vertices. Use the dual of the generic two-dimensional rigidity matroid on these edges.",
    "why": "One brace makes the entire hinged graph rigid. Further braces leave its rigidity rank at 11, but concentrating them at one vertex versus distributing them changes which edge removals destroy rigidity. The duals therefore have fixed rank 5 or 6 within each batch but different flat incidences. Both ranks give a quadratic gamma polynomial, allowing a direct comparison with the paper’s nonmatroid example 4+19t+23t², whose discriminant is −7.",
    "compute": "Enumerate brace sets up to permutations of each triple and interchange of the two pieces. Compute the primal subset ranks by Laman independence: an independent edge set has at most 2|X|−3 edges on each vertex set X with |X| ≥ 2. Use r*(A) = |A|−11+r(E−A) to enumerate dual flats, then compute G = g₀+g₁t+g₂t² by Theorem 4.9. Each graph has at most 17 edges. Compare D = g₁²−4g₀g₂ across all brace orbits.",
    "progress_signal": "D < 0, together with the brace list and expanded H*, is an exact counterexample certificate. If all pass, report the exact minimum of g₁²/(4g₀g₂) and its brace orbit: this measures distance from the collision threshold 1 without mistaking a near miss for evidence against the conjecture, which the current log favors."
  }
]
