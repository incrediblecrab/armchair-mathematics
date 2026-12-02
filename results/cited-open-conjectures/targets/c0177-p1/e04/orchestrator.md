{
  "action": "deepen",
  "reason": "The earlier three-edge joins used Petersen-derived pieces. Two different, individually colourable fragments could impose incompatible requirements across the same cut. A small boundary signature makes it possible to test many such pairs exactly.",
  "hypothesis": {
    "idea": "A counterexample can be formed by deleting one vertex from each of two connected cubic graphs and matching the three exposed neighbours on one side to those on the other.",
    "why": "For each fragment colouring, record each port's colour and its distances to C and D, capped at 2 and 3 respectively. These data detect every conflict on a path crossing one join edge. A forbidden shortest path crossing twice must have length three: its endpoints are D ports whose matched partners are adjacent. Thus the signatures plus port adjacency give an exact compatibility test.",
    "compute": "Enumerate connected vertex-deleted fragments from simple cubic graphs in increasing base order through 16, skipping deletions that disconnect the fragment. Deduplicate signature sets up to port permutation and test all six matchings between each pair, including two copies of one fragment. For any pair with no compatible signatures, exclude Petersen by isomorphism, save the joined edge list, and independently certify it by exhausting disjoint admissible C,D and exhibiting a residual odd cycle for every pair."
  }
}
