{
  "action": "deepen",
  "reason": "Any 13 hits of span at most 56 contain five hits of span at most 18: the spans from hit 1 to 5, 5 to 9, and 9 to 13 sum to at most 56. This gives a finite set of short five-index patterns to test, including the rigid pattern that defeats the previous quartet search.",
  "hypothesis": {
    "idea": "Every candidate 13-hit index set in the first open window contains an affine copy of a five-index pattern whose classified progressions are incompatible with a primitive step above 1,048,576.",
    "why": "For hits at indices t+d j with j starting at 0, let w² be the term at t. The normalized squares are 1+rj with r=dq/w². Since gcd(q,w)=1, q divides the reduced numerator of r. Thus a complete list of slopes for one pattern can exclude every translated and dilated copy at once.",
    "compute": "Enumerate normalized five-index patterns of diameter at most 18. Use only certified complete slope lists; forbid a pattern if no positive slope numerator has a divisor above the cutoff. Combine these exclusions with certified quartet obstructions and test whether 13 indices in 0..56 can survive, fixing the first hit at 0. Return a checkable infeasibility certificate or an explicit surviving mask with its unclassified short patterns. A surviving mask is not a counterexample."
  }
}
