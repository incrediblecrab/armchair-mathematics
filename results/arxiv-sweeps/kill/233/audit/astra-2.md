{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "“Figure 6: One possible conjecture for D∗” labels the curve “Frontier: 3d₂ = (1 − 4d₁)(1 + 2d₁)”. §5.2: “The case p = 2 would yield a particularly pleasant quadratic frontier, see Figure 6.” Definition 1.2 (Fractional-decomposition domain): “Let D∗ be the set of all pairs (d₁, d₂) ∈ (0, 1] × [0, 1] such that the following holds for every integer n large enough. Let (G, H) be a two-dimensional simplicial complex of order n satisfying δ(G) ≥ (1 − d₁)n, and ∆₂ᵐⁱˢˢ(H, G) ≤ d₂n. Then there exists a fractional triangle-decomposition of (G, H), that is a fractional triangle-decomposition of G using triangles in H.”",
  "reason": "The supremum describes the specific frontier in Figure 6 without asserting that its boundary belongs to D∗. For every integer k ≥ 1, the simple complete seven-partite graph with one part of size k and six of size 3k has n = 19k and minimum degree 16k = (1 − 3/19)n. No class pair occurs in two forbidden types, so each edge loses at most 3k triangles, with equality for edges between classes 0 and 1. The negative class pairs form two disjoint triangles, {1,3,5} and {2,4,6}, both forbidden, so every allowed triangle has weight 0 or 192, yet the total edge weight is (99·64 − 54·128)k² = −576k². Thus fractional decomposition fails for arbitrarily large n at every allowed load y ≥ 3/19, giving F(3/19) ≤ 3/19 = 171/1083 < 175/1083, the proposed value. No such witness is identified in the supplied text, and Proposition 1.7’s “D∗ ⊆ Q”, with “Q := {(d₁, d₂) ∈ [0, 1]² : d₁ ≤ 1/4, 2d₁ + 3d₂ < 1}”, does not exclude this point since 2d₁ + 3d₂ = 15/19.",
  "check_next": "The certificate can be checked without an LP: multiply each edge-coverage equation by its listed edge weight and sum. Grouping by edges gives −576k²; grouping by allowed triangles gives a nonnegative sum."
}
