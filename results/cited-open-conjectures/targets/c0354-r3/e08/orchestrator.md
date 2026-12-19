{
  "action": "deepen",
  "reason": "The fixed-8-block exclusion at (36,2,6) tells us which constraint must change: different traces must be allowed to certify 2-intersection on different coordinates. Five shared bits give 32 traces, enough to vary both constraints while retaining the known optimum as an exact baseline.",
  "hypothesis": {
    "idea": "Split the coordinates as 5 private left, 5 shared, and 26 private right. For each shared trace Z, independently choose a simplicial initial segment of x_Z left omission sets and one of y_Z right inclusion sets. Take their Cartesian product on that trace. Partial private ranks allow exchanges unavailable to whole-rank constructions.",
    "why": "The optimal 8-block product is represented exactly: assign three shared bits to the left block and two to the right. But the model does not require that assignment to stay fixed. Its cardinality is exactly Σ_Z x_Z y_Z, and validity can be checked on just the occupied trace pairs.",
    "compute": "Write U_d(a,b) for the maximum union size of a member of each of the size-a and size-b simplicial initial segments on d bits. For every occupied Z,W, including Z=W, impose U_5(x_Z,x_W) ≤ 5−2+|Z∩W| and U_26(y_Z,y_W) ≤ 26−6+5−|Z∪W|. Tabulate these bounds exactly by binomial counts or Harper neighborhoods. Allow all 33 left sizes; start the right-size menu with full ranks and partial-rank lex cuts determined by the first three bits. Verify that the menu attains 4,305,482,709, then search for a strictly larger sum rather than another tie. For any improvement, return all 32 size pairs and independently recompute the two worst trace-pair bounds. A negative result excludes only the menu searched."
  }
}
