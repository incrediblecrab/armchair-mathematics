{
  "action": "deepen",
  "reason": "The (4,7) near miss has a reproducible seed, and an unrestricted search at the conjectured value needs only 210 edge variables. This can settle whether a counterexample exists at that pair, rather than ruling out another template.",
  "hypothesis": {
    "idea": "Recolour the distance-threshold seed on [21] to destroy every blue AP_7 without creating a red MC_4. Allow changes in both directions.",
    "why": "Colour ij blue exactly when j−i≤6 for i<j. A red increasing path of three edges would span at least 21, but the maximum span is 20. A blue AP_7 must have its outer edge blue, so its seven vertices must be consecutive. Thus the seed has exactly 15 blue AP_7 copies and no red MC_4.",
    "compute": "Run unrestricted SAT with the seed as a branching preference, not a constraint. For each a<b<c<d, require at least one of ab,bc,cd,ad to be blue. For each a<b<c<d<e<f<g, require at least one of ag,bg,bf,cf,ce,de to be red. If SAT, output the red edge list and independently enumerate all 4- and 7-subsets to certify both forbidden-copy counts are zero. Since T(4,7)=21, that certificate refutes the conjecture. If UNSAT, retain a checked proof; it establishes only R_ord(MC_4,AP_7)≤21."
  }
}
