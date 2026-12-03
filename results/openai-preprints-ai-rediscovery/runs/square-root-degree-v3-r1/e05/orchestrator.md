{
  "action": "synth",
  "reason": "The fixed-point searches required one gate to reproduce its own bias. That restriction is unnecessary: fresh selector bits can mix gates with different output biases while adding only a constant to the degree recurrence. This lets the existing derivative tables test a larger class of amplifiers.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search first for a mixture at one dyadic bias, then for two bias types that amplify each other. Use disjoint child blocks for each selector branch. Reflect a child's underlying uniform inputs to align its singleton sum with the parent derivative without changing its bias.",
    "why": "For gates of degree at most d, a fixed selector gives D_next ≤ d·D + O(1). Let A[j,k] be the selector-weighted sum of absolute coordinate derivatives from children of bias type k to parent type j. Exact reproduction of the type biases and a positive vector v with Av > √d·v give singleton growth faster than √D. Encoding selector bits as parities of fresh pairs makes their singleton contributions zero.",
    "compute": "For each dyadic input probability p, form the upper hull of (output probability, sum of absolute derivatives) from the cubic and quartic tables, including constant gates. Test the hull at output p against √d. If there is no hit, enumerate two-type input assignments and search pairs of rows for Av > √d·v. Certify a strict hit using dyadic selector weights: round branch weights down and use the two constant branches to restore the exact target bias within the strict margin. Return the gate tables, weights, biases and rational v for Lean."
  }
}
