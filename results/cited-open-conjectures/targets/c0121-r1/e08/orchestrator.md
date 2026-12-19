{
  "action": "extremes",
  "reason": "The exposed-face tests do not control coefficients just inside a face. In those layers, unequal powers give an exact test: if the middle coefficient grows too slowly relative to its neighbors, log-concavity must fail at a finite power.",
  "hypothesis": {
    "idea": "Search for a positive midpoint deficit near a Newton-polytope vertex. Two neighboring exponents may admit more choices from the high-power factors than their midpoint does, even when the slice has interval support.",
    "why": "Choose an integral weight w with a unique maximizing exponent u_i in each factor F_i, and give F_i power m^{s_i}, with s_i in {1,2}. Write V(m)=sum_i m^{s_i}u_i. After dividing by the coefficient at V(m), the coefficient at V(m)+b is a polynomial P_b(m): each nonmaximal term costs at least one unit of weight, so at most -w·b copies can change. If 2 deg P_b < deg P_{b-e_j} + deg P_{b+e_j}, the full slice eventually violates log-concavity. If the middle degree is below both neighbors, unimodality fails too.",
    "compute": "Start in the A12 15-gon seed with diagonals (2i,2i+2) for 0≤i≤6, plus (0,4),(4,8),(8,12),(0,12),(0,8). Use compatible subsets of its one-vertex rotation and single flips of that rotation. Compute each factor by Ptolemy. For several separating weights w, use exact multinomial dynamic programming through weight loss 12; compare only triples whose three offsets are inside the cutoff, so no contributing term is omitted. Screen degrees first; for ties, compare the exact polynomials. For any predicted failure, find an explicit integer m and report the seed, powered monomial, exponent and three exact coefficients. Its own cluster supplies the passing seed."
  }
}
