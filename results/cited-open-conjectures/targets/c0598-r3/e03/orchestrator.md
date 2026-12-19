{
  "action": "deepen",
  "reason": "A three-cop loss forces a second induced cycle disjoint from any chosen induced C5. This gives the unrestricted adjacency search a stronger starting point than a C5 and P5 alone, without imposing symmetry or whole-trace assumptions.",
  "hypothesis": {
    "idea": "Search at k=6 around an induced C5 and a second induced cycle H of length 4, 5, or 6. Choose two nonadjacent vertices a,b of the C5 and require H to lie outside N[a] ∪ N[b].",
    "why": "Park cops at a and b. If every component outside their closed neighborhoods is one-cop-win, the third cop can enter the robber's component and win there; crossing a guarded neighborhood loses on the next cop turn. Thus a counterexample has a component that is not one-cop-win. Since connected chordal graphs are one-cop-win, that component contains an induced cycle H of length at least four. P6-freeness bounds its length by six, and a,b dominate the original C5, so H is disjoint from it. This condition holds for all five nonadjacent pairs on the C5, though their witness cycles may overlap.",
    "compute": "Enumerate the two-cycle seeds up to symmetry, allowing every cross-edge pattern consistent with the guards, including no cross-edges. Extend by increasing order with unrestricted vertices. Require an induced P5 anywhere and a residual cycle witness for each of the five guard pairs. Add cuts on explicit induced P6s. On each completed graph, reject if any guard pair leaves only dismantlable components; do not prune its extensions on that basis. For survivors, exhaust chordless paths and compute the exact three-cop evasion trap with passes and coverage of every initial placement. Report an explicit certified survivor or the orders fully excluded."
  }
}
