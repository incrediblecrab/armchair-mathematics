{
  "action": "team",
  "reason": "Affine A3 already exhibits the mechanism needed for failure: a positive neighbor can lose adjacency on taking its maximal lift. But an upward simple left move sx preserves every right descent of x, since prepending s to a reduced word for x ending in j gives a reduced word for sx ending in j. Thus a counterexample must have no positive upward simple neighbor.",
  "hypothesis": {
    "idea": "Test whether all positive neighbors can be lost at once in three regimes: longer affine A3 intervals, affine D4 with three or four commuting leaf descents, and affine C3 with a noncommuting parabolic on a double bond.",
    "why": "Longer A3 intervals test whether the surviving detector in the regression case persists. D4 supplies more independent descents that can exclude different neighbors. C3 tests the same obstruction with a longer maximal lift in a rank-two parabolic.",
    "compute": "Enumerate all affine A3 tops through length 20 and the indicated D4 and C3 right-maximal tops through length 16, without requiring left maximality. For each w, compute full-interval reflection degrees and propagate positivity downward along covers. Retain x with degree ℓ(w), positivity above, and no positive upward simple neighbor. Set J=D_R(x)∩D_R(w). For every positive upward reflection neighbor y, including noncovers, compute J∖D_R(y). A failure occurs exactly when every such difference is nonempty. For the first hit, independently reconstruct the subword interval and report reduced words for x,w, a positive witness with its exact degree, and every upward neighbor in M_J∩I_w with its degree."
  }
}
