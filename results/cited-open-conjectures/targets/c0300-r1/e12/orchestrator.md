{
  "action": "synth",
  "reason": "The evidence favors the fractional bound. The reflected-double argument appears to extend to unequal patches: its coupling conditions depend on two port statistics, not on the patches having identical laws.",
  "hypothesis": {
    "idea": "A vertex-minimal counterexample cannot have a three-edge cut with three distinct, pairwise nonadjacent ports on each side. Each side can obtain its own exact 3/8-marginal law with empty-mask probability at least 3/8 and probability of selecting at least two ports at most 1/2.",
    "why": "Label matched ports alike. For an upward-closed mask family U, let D(U) consist of masks whose complements are not in U. Disjoint coupling requires and suffices that P_X(U)+P_Y(D(U))≤1 for every U. If all masks in either family contain a fixed port, its probability is at most 3/8, and the other nontrivial family has probability at most 5/8 by the empty-mask bound. The only remaining nontrivial U is the family of masks of size at least two. It is self-dual, so the two 1/2 bounds suffice.",
    "compute": "Verify the classification over all 20 upward-closed families, then check that the cap, added-edge, and six-cycle arguments supply the two statistics independently on each side using only smaller eligible graphs. If this closes the nonadjacent-port case, focus the unequal-patch search on cuts with adjacent ports, where the empty-mask probability is at most 1/4."
  }
}
