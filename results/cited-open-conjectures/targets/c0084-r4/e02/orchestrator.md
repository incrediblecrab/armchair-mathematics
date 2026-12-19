{
  "action": "team",
  "reason": "B5 shows that common descents can exclude some positive neighbors. Test whether they can exclude the last one in three settings not covered by that search, including one where an exhaustive negative result is inexpensive.",
  "hypothesis": {
    "idea": "Test finite F4 exhaustively; affine C3 (diagram 4–3–4), prioritizing pairs sharing both end descents; and the crystallographic hyperbolic chain with m01=4, m12=6, m02=2, prioritizing pairs with two common descents.",
    "why": "F4 tests interacting long- and short-root subsystems in only 1,152 elements. Affine C3 tests simultaneous descent constraints at opposite ends of the diagram. The hyperbolic chain tests overlapping B2 and G2 parabolics without restricting the tops to a translation family.",
    "compute": "In each infinite group, enumerate all tops through length 16 first. Build each full interval by subwords. For each vertex, delete each letter of one reduced word and evaluate the result even when the remaining word is nonreduced; accumulate the resulting reflection edges at both endpoints. Filter for q_w(x)=0 and an actual positive witness z in [x,w]. With K=D_R(x)∩D_R(w), test every upward neighbor retaining K. For a failure, report reduced words for x,w,z, the set K, and the complete list of eligible neighbors with their ambient degrees. Otherwise report the number of filtered pairs tested, distinguishing a successful neighbor test from a vacuous one."
  }
}
