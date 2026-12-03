{
  "action": "deepen",
  "reason": "Deficient support gives a necessary condition on every putative minimum-order obstruction: for each vertex v, some deletion d must force every nonzero deletion dual to use v. Otherwise choose one dual per deletion avoiding v; the resulting n rows use at most n−1 sources and glue by `small_support_glues`.",
  "direction": "P",
  "hypothesis": {
    "idea": "Draw d→v when deleting d forces v. Deletion duals assign zero to the deleted vertex, so these arcs contain a directed cycle of length at least two. Target mutual forcing first: compare the two forcing certificates against the same dual of the graph with both vertices deleted.",
    "why": "By LP separation, d→v supplies nonnegative weights on G−d giving strictly positive gaps at every surviving row except v. The weight at v must be positive: otherwise removing v preserves those strict gaps, since it can only lose second neighbors of positive weight. This gives a quantitative constraint to pair with the reverse certificate; a forcing cycle alone is not a contradiction.",
    "compute": "Recover the unresolved graph encodings where possible. For each ordered pair, produce either a rational deletion dual avoiding v or a rational strict separator. For mutual pairs, keep the exact private-second losses in both deletion orders and test whether a common double-deletion dual yields enough off-diagonal cancellation to glue the two rows. Retain exact certificates on either side."
  }
}
