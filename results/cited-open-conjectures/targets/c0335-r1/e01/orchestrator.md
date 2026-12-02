{
  "action": "team",
  "reason": "Test three regimes in parallel: enumerate all nonisomorphic trees through n=18, grouped by (n, Δ); for larger trees, relocate a pendant subtree of the complete tree to a different depth while preserving Δ; and keep the level sizes fixed but redistribute the last-level leaves across root branches, especially one leaf before or after a branch fills. The latter two searches separate changes in depth from changes in branch balance.",
  "hypothesis": {
    "idea": "A near-tie in total pairwise distance may reverse when pairs are weighted by Perron-vector entries.",
    "why": "Total distance weights every pair equally, whereas the distance-matrix Rayleigh quotient gives pair (i,j) weight proportional to x_i x_j. Use the spectral radius itself to screen candidates; do not discard a tree merely because its total distance is larger.",
    "compute": "Construct the baseline C by breadth-first consecutive filling. For each numerical hit T, retain its edge list, verify its order and maximum degree, and compute both integer distance matrices. Certify the strict comparison with positive integer vectors u,v and a rational q satisfying D(T)u < q u and D(C)v > q v componentwise. This proves ρ(T) < q < ρ(C) without relying on rounded eigenvalues."
  }
}
