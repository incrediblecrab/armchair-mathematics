{
  "action": "deepen",
  "reason": "The 73,370 filling checks ruled out preserving the marked neighborhoods, not preserving their coloring conflict. A filling can change several neighborhoods yet leave at least one star deficient in every coloring. The known two- and three-target cores give a reproducible way to test this without the missing BC seed.",
  "hypothesis": {
    "idea": "Some conflicting core admits triangulated face fillings that can repair each deficient star separately but cannot repair them all in the same coloring.",
    "why": "Fillings in different faces must agree on shared vertex colors. Even when they agree, the colors they contribute at a shared vertex may repeat rather than supply the third color it needs.",
    "compute": "Regenerate the marked cores through order 11 and try each plane embedding and outer face with simple bounded facial cycles. For each remaining nontriangular face, enumerate triangulated disk fillings in increasing order. For each boundary word, retain the joint tuples of neighbor-color sets contributed at all corners by assignments satisfying every internal star. Join these tables over every unrestricted core coloring, including those violating an original low star: a filling might repair it. At each core vertex union the original and contributed colors and test against min(final degree,3). Reject gluings with duplicate edges. If a legal filling tuple has no passing assignment, archive its facial walks and independently count unrestricted valid maps on the assembled graph."
  }
}
