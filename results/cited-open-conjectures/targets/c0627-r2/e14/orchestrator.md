{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the thirteen-point case at (q,k,r)=(9,5,5) has a sharply constrained untested regime. After reserving nine equal terms, four is the minimum number of labels with multiplicity at least six. At that minimum, the 76 residual multiplicities must be four eights and nine fives, with exactly one entry reduced by one.",
  "hypothesis": {
    "idea": "Every placement and lift of this four-heavy pattern admits a 45-term zero sum. Classify the projected placements that evade the residual packet test before searching any lifts.",
    "why": "The residual sequence supplies exactly 17 packets of three equal terms: two at each heavy label and one at each other label. A zero sum of 3, 6, 12, or 15 projected packets succeeds by the established block reductions. Thus a placement survives precisely when every nonempty zero sum of tagged packets (g mod 3,1) has length nine.",
    "compute": "Choose a basis from the four doubled tagged columns and enumerate the other columns modulo its span first. For each nonempty selection of nonbasis packets summing to zero in the quotient, the unique cancelling basis coefficients in {0,1,2} are available. Require their integer sum plus the selection length to equal nine; prune on the first violation. This also handles dependent or coincident heavy projections. For each survivor and anchor choice, restore the three anchor packets and compute all ten-of-twenty packet sums. If they cover C_3^5, the ternary lemma gives 15 of the 25 unpacketed terms summing into 3C_9^5, and ten packets cancel that sum. Only for remaining placements enumerate lifts and apply the exact length-45 residue test; a missing packet sum alone is not a counterexample."
  }
}
