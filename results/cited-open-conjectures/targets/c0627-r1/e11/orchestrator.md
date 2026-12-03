{
  "action": "extremes",
  "reason": "One extremal test can cover all remaining support sizes at once. For any length-186 cap matrix M on the 25 cells, h=floor(M/2) has total at least ceil((186−25)/2)=81. If every half-cap matrix of total 81 admits a 48-term zero sum modulo 8, doubling closes the entire capped A×A family, including every cellwise +8 twist.",
  "hypothesis": {
    "idea": "Every 5×5 integer matrix h with entries in [0,7] and total 81 contains a profile Y≤h of length 48 and sum zero modulo 8.",
    "why": "Feasibility is monotone: any larger half-cap matrix can be trimmed to total 81. The test is sharp for this method: every such h has exactly 25 length-186 lifts with that half-cap, namely M=2h+1−e_d, one for each cell d.",
    "compute": "Search for h of total 81 using the exact margin-flow test as an oracle. Whenever it returns Y, require future matrices to satisfy h_e<Y_e for at least one cell with Y_e>0; apply the same constraint to symmetry images. Infeasibility proves the hypothesis. If a surviving h has no Y, test its 25 lifts at length 96 modulo 16 without restricting counts to be even. Report a counterexample only for an explicit lift and twist with exact indexed coefficient N₉₆=0."
  }
}
