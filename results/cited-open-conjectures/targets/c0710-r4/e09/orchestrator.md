{
  "action": "deepen",
  "reason": "The five-hit pattern {0,3,4,10,13} occurs in 2,414 surviving length-57 masks. Classifying its rational slopes would test all those masks without a height cutoff.",
  "hypothesis": {
    "idea": "Use quadratic Chabauty on the genus-five curve defined by r_i²=a+iq for i in S={0,3,4,10,13}, up to projective scaling of the roots.",
    "why": "For each four-element subset D of S, the curve maps to E_D: Y²=∏_{i∈D}(X+i) via X=a/q and Y=∏_{i∈D}r_i/q². The five distinct sign characters split the Jacobian up to isogeny into these elliptic factors. Its Néron–Severi rank is therefore at least five, so a total Mordell–Weil rank at most eight suffices for the quadratic Chabauty rank inequality.",
    "compute": "Certify rank bounds for the five factors first. If their sum is at most eight, attempt to certify the rational-point list, starting at the good prime 11. For each nonconstant slope, test every recorded shift, dilation and reversal by exact integer square counts. Only a progression with at least 13 hits in 57 terms beats the benchmark of 12; an unresolved residue disk is not an exclusion."
  }
}
