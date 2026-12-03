{
  "action": "team",
  "reason": "The evidence favors the assertion, but any failure can be localized to two edges. For fixed w and K=D_R(w), let P be the positive maximal representatives below w, and let H consist of P and its eligible upward-edge predecessors. Maximal projection preserves positivity, so the assertion is equivalent to H being a lower ideal. If it fails, some quotient cover x⋖b has x outside H and b in H. Since that cover is itself eligible, b cannot be positive; hence b→p for some p in P.",
  "hypothesis": {
    "idea": "Search for a cover crossing into H, rather than trying to erase a preselected detector.",
    "why": "Such a crossing gives a positive witness p two edges above x and rules out every one-edge detector at x, including replacements outside the original reflection slice.",
    "compute": "Run three independent cover-closure screens: affine A₃ with adjacent descents K={1,2} through top length 22; affine C₃ with K={0,2,3} at quotient lengths 17–22, prioritizing extensions of the failed-lift starts; and affine D₄ at the previously tested triality-fixed tops, now including all nonfixed starts. Compute P from full-interval degrees. For any crossing, return explicit w,K,x,b,p and independently recount d_w(p), d_w(x), and d_w(y) for every eligible upward neighbor y of x."
  }
}
