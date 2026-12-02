{
  "action": "deepen",
  "reason": "Test overlapping hyperplane deletions rather than another split profile. For the family below, one chromatic polynomial gives every flag count needed for the exact root test, so graphs with many dependent deletion constraints are practical to search.",
  "hypothesis": {
    "idea": "For a graph G on n vertices and a subgroup D of F_q^× of order h, retain the projective points with every coordinate nonzero and v_i/v_j outside D for every edge ij. Search rank-7, 9 and 11 truncations of this matroid.",
    "why": "Every cycle creates dependencies among the deleted hyperplanes. Changing G at fixed n and edge count varies those dependencies without changing the number of deletions. This tests the complement of the arrangement, not the previously tested matroid of its normals.",
    "compute": "Write m=n+h|E(G)| and use q>m with h dividing q−1. The arrangement characteristic polynomial is h^n P_G((z−1)/h)=Σ_j c_j z^j, where P_G is the chromatic polynomial: over every extension field the coordinate cosets give a proper coloring. The number of surviving t-flats for t>0 is Σ_j c_j [j choose t]_q by Möbius inversion. Indeed, any t-space contained in no deleted hyperplane is spanned by retained points: the m restricted hyperplanes plus any one further proper hyperplane cannot cover it. All superspaces of such a flat survive, so Gaussian flag counts above the least positive rank give Q exactly. Start with all connected seven-vertex graphs, then test clique sums and complete multipartite graphs through n=12, prioritizing admissible q just above m. Use exact Sturm counts; verify any failure independently by the incidence inversion."
  }
}
