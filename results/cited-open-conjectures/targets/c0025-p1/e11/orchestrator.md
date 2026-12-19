{
  "action": "team",
  "reason": "Two exact searches need no ambient character table: E₇(2) and E₈(2) have only 128 and 256 semisimple classes, respectively, and one enumeration per group tests every maximal parabolic. In parallel, a named-action census can close the main gap in the reconstructed sporadic results.",
  "hypothesis": {
    "idea": "Test three sources of a missed counterexample: the seven maximal parabolic actions of E₇(2), the eight of E₈(2), and sporadic simple-group actions for which CTblLib supplies an actual primitive permutation character or maximal-subgroup fusion.",
    "why": "For a parabolic P with Levi L, an element su fixes a coset of P exactly when its semisimple part s is conjugate into L. Indeed, once s lies in L, its connected centralizer meets P in a parabolic containing a Sylow 2-subgroup of the rational centralizer, so u can be conjugated into P without moving s. This gives the full derangement proportion, not a torus subtotal.",
    "compute": "For each exceptional group, fuse the rational semisimple classes of every standard maximal Levi into the ambient group by Weyl-orbit reduction. For each Levi sum |C_G(s)|₂²/|C_G(s)| over the ambient classes absent from its image; require the unrestricted weights to sum to 1. For each sporadic action sum 1/|C_G(c)| over permutation-character zeros or classes outside the stored fusion image. Record the group, stabilizer and exact fraction for each action, distinguish unavailable data from exclusions, and retain the missing-class list for any strict violation."
  }
}
