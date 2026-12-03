{
  "action": "deepen",
  "reason": "The three-edge joins found no palette gap. A ring of four-terminal fragments can test a different obstruction: each fragment may admit four colours locally, yet their boundary assignments may not agree around the ring.",
  "hypothesis": {
    "idea": "Find a cyclic sequence of four-terminal fragments whose boundary assignments close with five colours but not with four.",
    "why": "Tracking both endpoint colours on each cut edge makes composition exact: every closed assignment gives a colouring, and every colouring gives a closed assignment. This tests all repeated-neighbour choices, not just a planted one.",
    "compute": "Delete two disjoint edges from each cubic parent through order 12 and from the Heawood graph. Keep connected fragments and try every ordering of the four terminals into two left and two right ports. For q=4,5, compute a Boolean transfer matrix indexed by the endpoint colours of two cut edges, oriented left-to-right. Enforce properness and the exact neighbourhood rule at every fragment vertex using the boundary colours. Search products of paired matrices, deduplicating identical pairs but retaining relative colour labels. Seek a product with empty diagonal for q=4 and nonempty diagonal for q=5. Rebuild any hit, check simplicity and connectivity, extract and directly verify its five-colouring, and produce a checkable UNSAT certificate for the full four-colour instance."
  }
}
