{
  "action": "deepen",
  "reason": "No counterexample has been certified. At degree 10, requiring escape vertices to coexist ruled out all 15 signatures that survived two rounds with independent escape choices. Testing that constraint at degree 11 could close order 27 without enumerating all 15-vertex cores.",
  "hypothesis": {
    "idea": "Every degree-11 patch admits a three-cop win when all proposed escapes must come from one P₆-free extension of maximum degree 11.",
    "why": "Even at unbounded order, only finitely many outside vertices matter to the patch test: every first step out of the patch uses an edge from a patch vertex. All branches must share those vertices, their adjacencies, and each patch vertex’s remaining degree budget.",
    "compute": "Test all 330 signatures, including those with deg(r)<11. Restrict cops to the patch and grant permanent evasion on any safe step outside. Use one shared pool of outside vertices, of size at most the sum of unused patch degrees; enforce degree and induced-P₆ constraints jointly. If signatures survive, specialize to order 27: exactly 10−|Y| outside-patch vertices belong to N(v) and 13−|B|−|J|−|U| belong to H. For any completed graph, check induced-P₆ absence and run the unrestricted three-cop greatest fixed point over every opening. Report timeouts as unresolved and local survivors only as candidates."
  }
}
