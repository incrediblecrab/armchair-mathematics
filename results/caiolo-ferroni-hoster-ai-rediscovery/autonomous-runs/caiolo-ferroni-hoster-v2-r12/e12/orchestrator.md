{
  "action": "deepen",
  "reason": "Test two incomparable rectangle deletions that touch every row but leave the graph connected. Fixing one shared color makes the surviving columns an explicit Cartesian product, so this regime can be searched without guessing which subspaces are flats.",
  "hypothesis": {
    "idea": "Over F₄, use left parts A₁,A₂ of sizes p,1 and right parts B₁,B₂,{c} of sizes 1,s,1. Delete A₁×B₂ and A₂×B₁ from the complete bipartite graph. Test the projective proper-coloring matroid and its truncations, starting with p,s≥2 and p+s≤6.",
    "why": "Normalize c=1. On the first arm, B₁=1 allows a p-cube of colorings of A₁; either other value forces A₁ to be constant. On the second arm, each of the two colors of A₂ allows an s-cube on B₂. The resulting (2^p+2)·2^(s+1) columns pair two different flat structures. Their Cartesian product has diagonal flats that a direct-sum calculation would miss.",
    "compute": "Start with (p,s)=(2,2): 48 columns in rank seven. Then test every ordered pair in the stated range at ranks 7 through full rank. Enumerate actual column spans, compressing by coordinate permutations and the linear involutions b_j↦b_j+a for b_j in B₂ and a the A₂ coordinate. Compute H* by incidence inversion and count the distinct negative, zero and positive roots of the square-free part of Q by exact Sturm arithmetic. Rebuild any violating polynomial independently from flag counts; failure of a previous separator alone is not a counterexample."
  }
}
