{
  "action": "team",
  "reason": "Test three small Weyl-group regimes in parallel. For each pair x ≤ w, only one parabolic needs testing: J = D_R(x) ∩ D_R(w), where D_R denotes right descents. This J is spherical, keeps both endpoints maximal, and excludes at least as many neighbors as any other admissible J. The defect and the interval do not depend on J.",
  "hypothesis": {
    "idea": "Look for x of zero defect below a positive-defect vertex, where every positive-defect upward reflection neighbor loses a right descent shared by x and w.",
    "why": "This descent-loss condition is exactly what makes a pair a counterexample for its largest admissible J. It does not assume the positive vertex is a cover or itself a reflection neighbor.",
    "compute": "Split the search into (1) finite B3 and B4, (2) finite D4 and F4, and (3) affine A2, C2, and G2 in increasing top length. For each w, form [e,w] by reduced subwords. For each y in it, delete each single letter from a reduced word for y and evaluate the remaining word without requiring it to be reduced; this gives all downward reflection neighbors and hence all interval degrees. For a hit, report reduced words for x, w, and a positive witness z, certify x ≤ z ≤ w, and list every upward neighbor of x in [e,w] with its degree and any missing descent from J."
  }
}
