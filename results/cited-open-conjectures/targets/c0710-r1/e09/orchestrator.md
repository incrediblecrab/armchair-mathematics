{
  "action": "synth",
  "reason": "The 34-shape cover excluded only the masks forced by 5∤q. The full 213-shape obstruction applies regardless of q and has not been tested against all 13-hit masks at N=57. This finite test either settles that length or identifies which patterns still need arithmetic work.",
  "hypothesis": {
    "idea": "Every 13-hit mask at N=57 contains a certified forbidden pattern or violates a known shorter-progression bound.",
    "why": "Translate the first hit to index 0. Since Q(52)=12, the last hit must be at 52, 53, 54, 55, or 56. In each of these five cases, every length-L arithmetic progression of indices contains at most Q(L) hits for L≤52, including progressions of stride greater than one.",
    "compute": "Recover the exact forbidden quartet list and forbid every translate and positive integral dilation that fits. Add the certified equal-sum, sextet, and five-block exclusions only within their proved scope. Search for exactly 13 hits in each of the five spans with the shorter-progression bounds enforced. Return a checkable unsatisfiability certificate for each empty case; otherwise report survivor counts and the six-hit patterns covering the most survivors. A surviving mask is not a counterexample."
  }
}
