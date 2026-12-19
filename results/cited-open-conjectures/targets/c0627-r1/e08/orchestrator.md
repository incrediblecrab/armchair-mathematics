{
  "action": "synth",
  "reason": "The closed b=33 family gives a new test for b=34 and 35: if two cap matrices admit the same margins, their integer midpoint does too. This can certify an even witness even when neither endpoint’s witness fits the midpoint.",
  "hypothesis": {
    "idea": "Every cap-7 matrix C of total 84 on at most 18 cells of A×A admits a 48-term zero sum modulo 8. This would close the entire 18-cell family at q=16, including arbitrary twists.",
    "why": "For any 18-cell M of total 186, floor(M/2) has total at least 84; trim it to C of total 84. On the 18 designated cells, counting zeros as even, let e be the number of even entries. Then sum floor(C/2)=33+e/2. The e=0 case is the closed b=33 family via M'=2C+1 on those cells. For e≥6 the cap-3 threshold of 36 gives a doubled witness. Only e=2 and e=4 remain.",
    "compute": "Start with e=2. If both even entries are positive, transfer one unit between them in each direction to form all-odd endpoints C+ and C−. Test for a common pair of row and column margins of total 48, each congruent mod 8 to a multiple of (−1,1,1,1,−2). Every flow cut for those margins holds at both endpoints, hence at C; integral flow then gives the witness. For e=4 try the three balanced sign splits. Cache successful margin pairs by support. For zero entries or a missed intersection, test all admissible margin pairs directly at C. A half-cap failure is not a counterexample: lift it to M'=2C+1 on the 18 cells and require the exact 96-term coefficient to vanish before claiming one."
  }
}
