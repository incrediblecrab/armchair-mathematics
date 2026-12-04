{
  "action": "deepen",
  "reason": "The 45 rank-4 placements admit a common reduction: at scale 8 there are only three capacity templates to test. This bypasses the undocumented q=32 quotient.",
  "hypothesis": {
    "idea": "Every rank-4 (9,8) placement has a 64- or 320-term zero-sum using each formal type a multiple of eight times. The reserved-64 argument makes either outcome sufficient.",
    "why": "Avoiding a 64-sum caps each multiplicity at 63. The sorted upper bounds are eight 63s, one 47 and three 31s, totaling 644. The length is 635, so the total deficit is only nine. After division by eight and flooring, at most one entry drops by one from (7,7,7,7,7,7,7,7,5,3,3,3). Thus it suffices to test a single drop in each of the three classes.",
    "compute": "For each template, seek counts c of total 8 or 40 with zero sum modulo 8. Normalize the nine heavy parity labels inside their affine 4-space; repeated heavy parity labels already give a 64-sum. For the lift from modulo 4 to 8, write g_i=a_i+4h_i. Each profile with sum c_i a_i divisible by 4 covers exactly the lifts satisfying sum (c_i mod 2)h_i = -(sum c_i a_i)/4 modulo 2. Group these syndromes by parity mask and solve for an uncovered lift. If one survives, restore the actual capacities and fiber constraints: failure of the scale-8 test is not a counterexample without an explicit sequence and exact N_320=0."
  }
}
