{
  "action": "deepen",
  "reason": "At (10,5,40), a degree-27 anchor forces a restriction on all 12 nonneighbors: each must have blue neighbors in all three neighborhood levels, and those neighbors must all lie on the same side of it. This directly constrains the unresolved gapped placements.",
  "hypothesis": {
    "idea": "Search the degree-27 branch by assigning each outsider a gap and a side, rather than a gap alone.",
    "why": "Read cyclically after the anchor z. Call x mixed if it has blue neighbors in N(z) both before and after it. All mixed vertices form a red clique: for mixed x<y, a blue xy would give the blue perimeter z,i,x,y,j using witnesses i<x and j>y. Thus at most nine vertices are mixed. Within N(z), vertices with no earlier blue neighbor form a red clique, as do those with no later blue neighbor. At degree 27 these two sets and the mixed set must therefore be disjoint sets of exactly nine. No outsider can be mixed, but it must touch each of the three sets in blue or create a red K10.",
    "compute": "For each surviving degree-27 neighborhood word, allow an outsider in a gap on a chosen side only if that side contains a member of every level. Force all its edges to N(z) on the opposite side red and require a blue neighbor in each level on the chosen side. Also force xy red whenever x<y, x has an earlier blue neighbor in N(z), and y has a later one. Solve jointly for the 12 outsiders, retaining every compatible linear cut, including cuts inside outsider runs. For any witness, report the coloring and independently count (I,R,C) at 40; track exhausted word–cut branches separately from timeouts."
  }
}
