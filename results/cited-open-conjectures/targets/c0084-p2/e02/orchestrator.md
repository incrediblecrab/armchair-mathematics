{
  "action": "extremes",
  "reason": "Both explicit near misses were rescued by a simple left ascent. That mechanism can be switched off exactly: if s is a left descent of w, left multiplication by s preserves I_w and conjugates reflection labels, so q_w(sx)=q_w(x).",
  "hypothesis": {
    "idea": "Test affine D4 with J the four commuting outer nodes, c the central node, and x=w_J. Search tops w in M_J with c a left descent.",
    "why": "The only simple left ascent of x is c. Thus when q_w(x)=0, no simple left neighbor can detect positive defect. A nonsimple neighbor must retain all four outer descents to rescue the assertion.",
    "compute": "Enumerate these tops by increasing length. At each zero-defect x, count all upward reflection neighbors in I_w and check that their number is exactly ℓ(w)−ℓ(x). Filter them by retention of J and compute their full-interval degrees. If none is positive, search [x,w] for a positive witness and report reduced words, exact degrees, and the complete eligible-neighbor list. If x=w_J yields no failure, extend to other x in M_J satisfying S∖D_L(x) ⊆ D_L(w), which keeps the same no-simple-rescue guarantee."
  }
}
