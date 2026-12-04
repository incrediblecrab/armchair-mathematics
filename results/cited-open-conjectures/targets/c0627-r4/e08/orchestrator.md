{
  "action": "deepen",
  "reason": "The 171 remaining placements admit a cheap test that covers every lift: use a reserved triple to make either 36 terms or nine. An eleven-token hole matters only if it is also a two-token hole.",
  "hypothesis": {
    "idea": "For each remaining placement, the attainable two-token and eleven-token sums together cover F₃⁴.",
    "why": "A putative witness must have a reserved triple with residue sum zero. Write its lifted sum as 3u. Eleven disjoint tokens summing to −u give 36 zero-sum terms; two give nine, which suffices by the nine-term reduction.",
    "compute": "For each placement of weight 16 and total token sum t, enumerate two- and five-token sums with the actual multiplicity bounds. The eleven-token sums are exactly t minus the five-token sums. Report every common hole z. If one survives, it is unique: every reserved zero-residue triple must then have lifted sum −3z. Test these simultaneous linear constraints on the lifts, enforcing distinctness of carriers at the same residue. Certify any candidate only by the original indexed count N=0."
  }
}
