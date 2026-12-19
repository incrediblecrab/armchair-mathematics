{
  "action": "deepen",
  "reason": "The ring calculation exhausted all lengths but only nine bases. Transfer containment gives an exact way to screen new lobes before searching more rings.",
  "hypothesis": {
    "idea": "A nonbridge edge deletion from a diameter-at-least-four cubic base may yield a transfer that, combined with other lobes, gives a ring product with no diagonal entry.",
    "why": "If every factor contains one of the 22 known transfers, its product contains a known product, which has a diagonal at every length at least two. Thus an obstruction needs at least one factor containing none of the 22. Losing the common profile alone is not enough.",
    "compute": "Enumerate nonbridge edge deletions up to symmetry in connected simple cubic bases of diameter at least four through order 16, retaining both port orientations. Screen for containment of known transfers and compute exact transfers for survivors. Search Boolean products of the inclusion-minimal old and new transfers, retaining a realizing word and distinguishing length one from length at least two. For any diagonal-free word of length at least two, reconstruct the ring and certify it independently: using distances in the intact graph, give a surviving odd cycle for every eligible B and every maximal eligible A disjoint from it."
  }
}
