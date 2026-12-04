{
  "action": "deepen",
  "reason": "Test connected double covers of the 144 four-colour-rejected cubic seeds. This reaches order 36 and is exhaustive for double covers of simple cubic bases through order 18: a four-colouring of any other base pulls back because the covering map is bijective on each open neighbourhood.",
  "hypothesis": {
    "idea": "A double cover of an uncolourable seed may admit an unrestricted colouring while still rejecting four colours.",
    "why": "The two copies of a base vertex can receive different colours, so the base's unrestricted obstruction need not survive. Unlike edge deletion, a cover preserves cubicity and every local neighbourhood constraint.",
    "compute": "Fix a spanning tree in each rejected base. Join equal sheets on tree edges; on each non-tree edge choose equal or opposite sheets. Enumerate every nonzero bit mask: these give all connected double covers up to sheet relabelling, at most 1,023 masks per base. Skip orders already settled and covers containing FFqbG as a subgraph. Test four colours first, then test each rejection with up to |V| labels, enforcing properness and exactly two neighbour colours at every vertex. For a hit, retain the base, ordered non-tree edges, mask, explicit upper colouring and a checkable four-colour UNSAT certificate."
  }
}
