{
  "action": "deepen",
  "reason": "At N=57, splitting the indices into [0,28] and [29,56] forces seven of any thirteen hits into a span of at most 28. Each such cluster supplies seven six-index tests, none of which requires a symmetric pair pattern or a bound on q.",
  "hypothesis": {
    "idea": "Use genus-two curves to exclude recurring sextets from the surviving masks.",
    "why": "For six hit indices I, t=a/q gives a rational point on y²=∏_{i∈I}(t+i), since the product of the six progression terms is a square and q⁶ is a square. Thus a certified rational-point list either excludes I or gives finitely many slopes to test. The two points at infinity give no slope, and branch points correspond to a zero term, already excluded for a win.",
    "compute": "Generate surviving masks under the known short-window constraints. Prioritize a translated or reflected sextet of span at most 28 that covers many masks. Compute a Jacobian rank bound; when it is below two, attempt a certified Chabauty computation. For each finite nonbranch slope, undo the normalization and count indices by exact rational-square ratios to one anchor term. Remove masks only after a complete exclusion; for any 13-hit slope, output the integer progression and its exact square indices."
  }
}
