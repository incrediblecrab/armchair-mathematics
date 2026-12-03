{
  "action": "deepen",
  "reason": "At k=3, order 13 has only one surviving parameter tuple up to transposition. An exact search can either produce a certificate or exclude the entire order without relying on sampling.",
  "hypothesis": {
    "idea": "Test whether a ten-edge forest on six high rows and seven high columns admits simultaneous criticality witnesses and a strongly 3-connected completion.",
    "why": "The three low-low edges form a matching. Every arc outside the forest has a tail of outdegree three or a head of indegree three, so its deletion already breaks strong 3-connectivity. Only the ten forest arcs need witnesses.",
    "compute": "Fix the three low-low edges. Enumerate the three-component forests up to side-preserving isomorphism, retaining isolates, and try each inequivalent choice of the degree-six high row. For each forest edge xy require a rectangle A×B with |A|+|B|=11 whose sole edge is xy. Enforce all rectangles against the same mixed-block variables, with the prescribed degrees and a perfect matching using only mixed edges. For each completion check Hall expansion |N(U)|≥min(13,|U|+3) for every nonempty row set U; if one fails, exclude that violation and continue. For a survivor, contract the matching, output the adjacency masks, verify connectivity after every deletion of at most two vertices, and give a sole-crossing cut for every arc."
  }
}
