{
  "action": "deepen",
  "reason": "Fifteen odd multiplicities is the first unresolved case in C₃⁷. Marking two singletons turns the search for a 15-term zero sum into a linear test that can reject every lift of a projected configuration at once.",
  "hypothesis": {
    "idea": "Test whether any zero-total cap T=U²W with seven pairs and sixteen residual singletons avoids length 15. Affinely normalize two marked singletons to ±e₇ and delete them. The remaining 28 terms B still sum to zero. Project B onto C₃⁶ along e₇, leaving one unknown last-coordinate tag per block.",
    "why": "A 14-term selection in B with projected sum zero must have tag sum zero: either nonzero tag is canceled by one marked singleton. A 13-term selection with projected sum zero must instead have nonzero tag sum, since both marked singletons could be added. These conditions are sufficient too: complementation in T covers selections using neither mark.",
    "compute": "Enumerate projected cores and singleton extensions up to symmetry. Let P be the projection matrix and L the F₃-span of the total multiplicity vector and all projected-zero 14-term occupancy vectors. Reject if any projected-zero 13-term vector lies in L. Otherwise test tags in L⊥ modulo row(P) for nonvanishing on every such 13-term vector. Apply the span test to prefixes using only relations already present. For any surviving lift, delete one mark and independently compute the indexed 15-term coefficient on the resulting 29 terms; only a zero coefficient certifies a counterexample."
  }
}
