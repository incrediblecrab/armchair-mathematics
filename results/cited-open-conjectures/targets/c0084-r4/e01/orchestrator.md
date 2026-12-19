{
  "action": "team",
  "reason": "For fixed x and w, one parabolic choice suffices: J* = D_R(x) ∩ D_R(w). It is spherical, contains every admissible J, and keeps x and w maximal while excluding as many neighbors as possible. Any counterexample for this pair survives at J*.",
  "hypothesis": {
    "idea": "Look for a zero-defect x below a positive-defect vertex where every positive-defect upward neighbor of x loses at least one descent in J*. Search finite B3/B4/F4, low-rank affine Weyl groups, and indefinite rank-three Weyl groups in parallel.",
    "why": "The witness and the neighbors play different roles: the witness can be anywhere in [x,w], but only neighbors retaining all descents in J* can rescue the assertion.",
    "compute": "Enumerate w by increasing length and construct I_w by the subword criterion. For each v in I_w, delete each letter of one reduced word for v, retaining the resulting group element even when the shortened word is not reduced. Strong exchange gives exactly the downward reflection neighbors this way. Count both endpoints of each edge to compute q. For each hit, return reduced words for x, w and a positive witness, J*, and the complete list of upward neighbors of x in I_w with their defects and right descent sets."
  }
}
