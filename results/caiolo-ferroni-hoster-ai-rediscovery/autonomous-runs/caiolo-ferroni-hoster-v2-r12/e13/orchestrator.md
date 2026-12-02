{
  "action": "deepen",
  "reason": "Deleting three disjoint rectangles gives a connected graph with no untouched vertex. Over F₄, exactly two projective columns depend on all three deletions. Adding them one at a time isolates an interaction the earlier rectangle tests did not cover.",
  "hypothesis": {
    "idea": "Partition each side of a complete bipartite graph into three nonempty blocks Aᵢ and Bᵢ, and delete Aᵢ×Bᵢ for i=1,2,3. Test the F₄ matroid of projective proper-coloring columns and its truncations.",
    "why": "A color used on both sides must be confined to one matched block pair. Exactly two shared colors are impossible: a third pair would need a private color on each side. With three shared colors, each pair is monochromatic and the pairs have distinct colors. The six assignments give exactly two columns modulo scalar multiplication.",
    "compute": "Enumerate block-size profiles up to simultaneous block permutation and side exchange, starting with 7≤n≤9 total vertices. Generate columns with zero or one shared color, then add one and then both exceptional columns. At each stage and truncation rank 7≤r≤n, compute Q from actual flat flags. Count distinct negative roots of its square-free part by Sturm, accounting separately for roots at zero; failure of a previous separator is not a counterexample. For any failure of real-rootedness, report the block sizes, retained columns and rank, and independently reconstruct H* by incidence inversion for the exact certificate."
  }
}
