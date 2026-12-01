[
  {
    "id": "H1",
    "idea": "Give the two incompatible hyperplanes in the binary K₇−06 obstruction one new point each, then optimize over legal placements of the second point.",
    "why": "The evidence favors the conjecture: the known negative discriminant comes from an illegal mixture. Two successive extensions test whether placing a point on one hyperplane changes the compensation forced when a second point is placed on the other.",
    "compute": "Use the logged binary seed with extra column e₀+e₁+e₂+e₄ and hyperplanes P=01236|45 and S=012345|6. Add p freely on P, then repeat with P and S exchanged. Add z on the other hyperplane but on no flat of rank ≤4. Its possible sets of containing hyperplanes are exactly the independent sets containing that mandatory hyperplane in the graph joining H,K when rk(H∩K)=4. Compute G relative to the free-z extension by Theorem 4.9: selecting H replaces H and the coatoms F∪{z} for rank-four F⊂H by H∪{z}. These changes are disjoint on an independent set, so L=81G(−1/9) has additive vertex weights. Use rational upper bounds to prune branches with L≤0.",
    "progress_signal": "A certified maximum L<0 excludes every placement in that branch. A legal L≥0 loses the strict separator but is not a counterexample. For G=A+Bt+Ct², report the selected hyperplanes and H*(x)=(1+x)⁵G(x/(1+x)²) only as a refutation if B²−4AC<0."
  },
  {
    "id": "H2",
    "idea": "Test duals of ternary rank-four configurations in which two rich lines can be made coplanar or skew without changing either of the two plane restrictions.",
    "why": "In the rank-three dual search, corrections from different lines added independently. Here two three-point affine rows with the same direction lie in a third plane together; rows with different directions are skew. Twisting one plane isolates this incidence change from changes in the two individual restrictions.",
    "compute": "In F₃⁴ take all four projective points (u,v,0,0), together with (a,1,0) for a∈A and (gb,0,1) for b∈B, where A,B are five-point subsets of F₃² and g∈GL₂(3). Start with A=B={(0,0),(1,0),(2,0),(0,1),(1,1)} and compare identity with coordinate swap. Then use one A and B per affine-equivalence class and all relative g. For each resulting N compute the 2¹⁴ dual ranks r_M(X)=|X|−4+r_N(E−X), extract flats, and compute the rank-ten H* by Propositions 4.6–4.7.",
    "progress_signal": "Different G for the identity and swap would establish a genuine interaction between the two rows. For a refutation, give A,B,g, the exact H*, and a Sturm count on (−∞,0) smaller than the degree of the square-free part of G; gamma positivity excludes positive roots and G(0)>0. Common rational separators across all twists would instead exclude this family."
  },
  {
    "id": "H3",
    "idea": "Search an unbounded family of rank-eight transversal matroids with the same six face multiplicities arranged in two different ways on a cube.",
    "why": "An element of face type F can be matched to any of its four vertices. Three faces meeting at a corner have only seven available vertices; three faces containing an opposite pair have eight. Making those three types abundant therefore concentrates flags inside a proper flat in one arrangement but not the other.",
    "compute": "Put k≥4 distinct elements on each of three faces and four on each remaining face. Test the triples {x=0,y=0,z=0} and {x=0,x=1,y=0}. Enumerate flats by six counts in {0,1,2,3,full}, using matching rank and binomial multiplicities for subflats. Compute the cubic G_k by Theorem 4.9 at k=4,…,13 and interpolate each coefficient. This interpolation is exact: four elements span their face type, so along a flag the largest proper subset of each varying type has size at most three. Choosing those subsets gives degree at most nine in k. Isolate the real zeros of the resulting discriminant to test its sign on integer k≥4.",
    "progress_signal": "A negative cubic discriminant at an integer k gives an explicit matroid and certifies nonreal zeros of H*(x)=(1+x)⁷G_k(x/(1+x)²). A negative interval containing no integer does not count. Certifying cubic degree and nonnegative discriminant at every admissible integer excludes both unbounded families."
  }
]
