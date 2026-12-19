{
  "action": "swarm",
  "reason": "The evidence favors the bound, but the latest round did not settle the eleven-point complements in ℤ/21 it targeted. Three nearby gaps admit unrestricted searches; a win in any one would be decisive.",
  "hypothesis": {
    "idea": "Test (n, |D|) = (21, 11), (25, 10), and (27, 9) in parallel, exhaustively over affine classes of D and without imposing symmetry on the family.",
    "why": "The first lane has just 1,464 classes, obtained by complementing the ten-point representatives. Their optimum does not transfer by complementation alone. In the other lanes, the overlap bounds rule out a win unless some nonzero shift has overlap at least 7 and 6, respectively.",
    "compute": "For each remaining D, enumerate distinct witness masks with their exact hole counts. For each minimum-weight anchor mask of popcount m≥3, discard its pool if the total is ≤2^|D|; otherwise solve maximum-weight clique on the pool, weighting each mask by its hole count and joining masks that intersect. For any strict excess, output B and the maximal holes, independently count their distinct subholes, and give a covering shift for every pairwise union, diagonals included. Report completed class counts separately from unfinished searches."
  }
}
