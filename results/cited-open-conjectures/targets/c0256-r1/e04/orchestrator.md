{
  "action": "team",
  "reason": "At modulus 512, every candidate needs at least 13 active unsigned steps, but at most 7 can be even: all even steps restrict to the denser parity class of J, which has at least 81 points in Z_128, so the previous clique bound applies. An odd active step can therefore be normalized to 1 by dilation. This gives a common starting point for three exact tests.",
  "hypothesis": {
    "idea": "The missing odds must both block progressions in many directions and block cubes with three equal odd generators. Testing those requirements together may exclude masks that survive the pair graph.",
    "why": "Let D=Z_256\\J, f(j)=3j+1, and W=D∪f^(-1)(D). An odd index k can belong to E only if both odd halves of 2k are blocked: for each half t, either t or 3t must be absent. Thus at most u=|W∩(W+128)|/2 odd indices are eligible. E then contains at least e−u even indices; their halves intersect E in at least 3e−2u−256 indices. This forces at least ceil((3e−2u−256)/2) active unsigned steps, sharpening the old bound whenever u<|D|.",
    "compute": "In parallel: (1) compute the normalized odd-step compatibility graph and bound its cliques, adding the weight-specific even-step cap from Z_128; (2) for o=170 downward, enumerate feasible step-1 omission masks while tractable, testing all translations for the exact u bound since f is not translation invariant; (3) for the lower weights, encode J, active steps, and the eligibility bound jointly as Boolean cardinality constraints, fixing step 1 but not the translation of J. Attempt even-set completion for surviving masks. Report a counterexample only with explicit A of size 321 and an exact zero ordered-cube count."
  }
}
