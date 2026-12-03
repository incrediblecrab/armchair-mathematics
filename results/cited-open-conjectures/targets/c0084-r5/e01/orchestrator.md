{
  "action": "team",
  "reason": "For fixed endpoints, only one parabolic needs testing: take J = D_R(x) ∩ D_R(w), where D_R is the right descent set. This J is spherical, keeps both endpoints maximal, and gives the fewest eligible neighbors. Any counterexample for a smaller J therefore survives this choice.",
  "hypothesis": {
    "idea": "Look for x of defect zero where every upward neighbor of positive defect loses a required right descent. Test three families in parallel: B3/B4/F4, branching type D4/D5, and length-bounded affine A2/C2/G2.",
    "why": "The descent filter can exclude a reflection neighbor even when its maximal coset representative lies above x: that representative need not itself be a reflection neighbor of x.",
    "compute": "Build each full interval [e,w] by subwords. For every y in it, delete each letter of a reduced word for y to enumerate its downward reflection edges, retaining non-cover edges too. Count degrees before applying any descent filter. For each candidate, record reduced words for x,w and a positive-defect witness z, certify x ≤ z ≤ w, and list every eligible upward neighbor of x with its exact degree."
  }
}
