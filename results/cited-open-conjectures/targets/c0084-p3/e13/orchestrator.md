{
  "action": "deepen",
  "reason": "The evidence favors the assertion, but the 56 affine A₃ starts with a unique noncover detector leave a targeted test: change a braid relation rather than extend the top, and check whether the sole detector disappears while a positive witness survives.",
  "hypothesis": {
    "idea": "In the affine A₃ diagram, replace one Coxeter exponent by infinity, keeping m₁₃=2 so J={1,3} remains finite. Test the four cycle bonds and the commuting pair {0,2} separately, using symmetric Cartan entries −2 for the changed bond.",
    "why": "Each modified Weyl group surjects onto the original by sending generators to their namesakes. Every reduced word for the original top gives a length-preserving lift, but words formerly identified by the removed braid can give different lifted tops. This isolates a change that could separate the unique detector from the witness; neither defect nor eligibility should be inferred from projection.",
    "compute": "Start with w=[−3,−4,18,−1] and x=[1,−2,7,4]. Enumerate distinct lifts of w from all its reduced words and retain tops maximal for J. Build each full lower interval by subwords. Compute degrees by deleting each letter of one reduced word per vertex, retaining nonreduced products and counting each resulting edge at both ends. Test lifts of x first, then all maximal zero-defect starts, allowing witnesses anywhere in [x,w]. Repeat on the remaining seed tops. For any failure, return the modified diagram, words for x,w,z, their degrees, and the complete eligible-neighbor degree list."
  }
}
