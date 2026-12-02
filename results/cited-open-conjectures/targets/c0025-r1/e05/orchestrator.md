{
  "action": "team",
  "reason": "The Tits minimum is settled. Three unexhausted sets of actions admit exact tests now, without assuming that a parabolic or the smallest-degree action minimizes δ.",
  "hypothesis": {
    "idea": "Test three sets in parallel: all remaining maximal stabilizers of G₂(3), G₂(4), ³D₄(2) and F₄(2); untested sporadic maximal stabilizers with available character tables; and primitive actions of simple unitary and orthogonal groups of degree at most 4095.",
    "why": "The ³D₄(2) results cover only two parabolics, the sporadic bounds cover individual stabilizers, and the symplectic fixed-form counts do not test unitary or orthogonal groups. Each branch therefore probes actions not excluded by the log.",
    "compute": "For each G/H, first sum 1/|C_G(g)| over G-classes whose element order does not occur in H. Skip the action if this lower bound reaches 89/325. For survivors, use a verified class fusion or the coset permutation character to identify every class disjoint from H. Report any strict failure with G, H, the zero-class labels and centralizer orders, and their exact reciprocal sum. Leave ambiguous fusions unresolved rather than treating a possible fusion as a certificate."
  }
}
