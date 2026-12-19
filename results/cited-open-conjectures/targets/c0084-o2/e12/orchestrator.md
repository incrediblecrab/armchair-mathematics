{
  "action": "synth",
  "reason": "The searches favor the assertion, but even detector counts do not explain why the last two cannot disappear. A local rule for passing a detector across a zero-to-zero cover would suffice, and the existing interval data can test it directly.",
  "hypothesis": {
    "idea": "Suppose x⋖v and both have defect zero. If v has a positive upward reflection neighbor, then some such neighbor p is reflection-adjacent to a positive upward neighbor y of x. Allow either orientation on the edge between p and y.",
    "why": "The four edges form a reflection square. If this rule holds, an undetected zero cannot have a cover that is a detected zero; nor can it have a positive cover. Following a saturated chain then proves lookup. The rule only requires one square per cover, not one for every detector.",
    "compute": "Write D(a) for the positive upward reflection neighbors of a and N(p) for all reflection neighbors in the interval. For each zero cover x⋖v with D(v) nonempty, test whether D(x) intersects the union of N(p) over p in D(v). Start with the two-detector cases in affine B₃ and (4,6,2), then test finite F₄. If the intersection is empty but D(x) is not, record the smallest failed square and search its top extensions for loss of the remaining detectors. Only report a counterexample after independently verifying D(x) is empty and exhibiting a positive vertex above x with exact degrees."
  }
}
