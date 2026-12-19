{
  "action": "team",
  "reason": "Split the remaining k=3, n=12 case into three exhaustive searches: (x,y)=(4,8), (5,7), and (6,6), up to reversal. With p=0, the light block F and heavy block H use four disjoint bipartite vertex classes, so they can be classified independently without fixing a diagonal matching.",
  "hypothesis": {
    "idea": "One split admits a completion in which every heavy edge is critical simultaneously and the two diagonal blocks each admit a perfect matching.",
    "why": "A critical heavy edge is the sole edge in a row-by-column rectangle with |A|+|B|=10: after contraction, the two omitted vertices are its separator. At least one side has size at most five, so searching small subsets on both sides loses no witnesses.",
    "compute": "Enumerate F with matching number at least 3 and H a forest, using 3≤|F|≤11−y and y+|F|≤|H|≤11. Solve for one completion satisfying the prescribed degrees, expansion, and all heavy-edge witnesses together. For (4,8), F is a three-edge matching, H is a tree, and the 4-by-4 diagonal block has only 4³ fillings before symmetry: each matched row omits one column. For any hit, contract the diagonal-block matchings and report the arc list, degree pairs, reachability after every deletion of at most two vertices, and a separator for each deleted arc."
  }
}
