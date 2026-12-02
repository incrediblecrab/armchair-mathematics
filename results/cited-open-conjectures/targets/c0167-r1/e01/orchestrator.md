{
  "action": "extremes",
  "reason": "Two disjoint copies of K_k satisfy equality. Joining them by one edge makes the graph admissible with a gap of only order 1/k. This gives a near-equality family and a concrete way to test whether concentrating more cross edges reverses the sign.",
  "hypothesis": {
    "idea": "Take cliques of orders a and b, mark p and q vertices respectively, and add all pq edges between the marked sets. Allow unequal clique orders and unequal marked fractions.",
    "why": "The exact identity n/2 - R = (1/2) sum_{uv in E}(1/sqrt(d_u) - 1/sqrt(d_v))^2 isolates the effect of degree imbalance. A violation occurs precisely when this deficit exceeds n/2 - 1 - lambda_2.",
    "compute": "Partition each clique into marked and unmarked vertices. Compute R from the edge counts between cells and the spectrum from the equitable quotient, with all remaining eigenvalues equal to -1. Test single-vertex, growing sublinear, and proportional marked sets, varying a-b near zero. For any negative gap, give the integer tuple and certify the strict inequality by rational intervals for the radicals and the isolated second eigenvalue."
  }
}
