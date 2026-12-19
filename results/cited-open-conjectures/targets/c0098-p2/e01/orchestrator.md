{
  "action": "swarm",
  "reason": "There is an exact near miss: for p ≡ 1 mod 3, let H have index 3 in F_p^*. The origin together with H on each coordinate axis gives p nonplanar points and exactly p+2 directions: three axial directions and |H| slopes on each of the three coordinate planes. This gives a benchmark alongside an independent small-prime search.",
  "hypothesis": {
    "idea": "Search for configurations where different pairs of supporting lines determine the same directions, rather than varying only the three axial subsets.",
    "why": "In the benchmark, directions from different axis pairs cannot coincide. With four or more supporting lines, such coincidences are possible, though they must offset the additional directions those lines generate.",
    "compute": "In parallel: exhaust p=7 after affine normalization to {0,e1,e2,e3}, pruning whenever the direction count exceeds 7; test small multiplicative-subgroup orbits on four or more lines, including configurations with coplanar triples; and test projective images of near misses by varying the plane at infinity over planes disjoint from the set. Certify any hit by listing its p points, a nonzero affine-basis determinant modulo p, and the complete secant-direction set normalized to first nonzero coordinate 1."
  }
}
