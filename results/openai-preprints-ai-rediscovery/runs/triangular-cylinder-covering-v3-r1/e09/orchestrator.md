{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search from the cover rather than from the body. Three independent axes are the first case not excluded by coplanar slicing, and triangular bases include the two-cylinder tetrahedral equality example. This lets several faces of the body move together while keeping coverage pointwise.",
  "hypothesis": {
    "idea": "Use axis coordinates and give each of three cylinders a triangular base. Write its side inequalities as L_ij(x) ≤ 0. For each of the 27 triples (j₁,j₂,j₃), choose nonnegative weights summing to one and impose Σᵢ wᵢ Lᵢⱼᵢ(x) ≤ 0. Intersect these halfspaces with a bounding box to obtain Q.",
    "why": "An uncovered point violates one side of every triangle, so it violates the imposed inequality for that triple. Conversely, for any convex body inside the cover, its affine image under the three selected side forms misses the open positive orthant. Separation gives exactly the required weights. Thus for fixed triangles this search can enlarge any covered convex body without decreasing its minimum shadow.",
    "compute": "Vary the triangles and separator weights, starting both near the opposite-edge equality cover and with three positive-area bases. For each full-dimensional Q, let S be the sum of coordinate base areas and enumerate the vertices v of its brightness unit ball {h_Q ≤ 1}. Optimize a unit-diagonal Gram matrix G for the three axes. Seek rational triangles, weights and G ≻ 0 satisfying 4 S² vᵀGv < 1 at every vertex; these finite checks certify a strict deficit without grid rounding."
  }
}
