{
  "action": "deepen",
  "reason": "Test n=12 next. The reported n=9 and n=10 sieves support the conjecture, but they do not cover n=12. Here the 24-direction identity gives a necessary condition on every 25-point counterexample, and the remaining horizontal test needs only three width states.",
  "hypothesis": {
    "idea": "Any counterexample at n=12 has a nonpositive-score height profile and a refinement by horizontal residue modulo 4 that avoids a forced 12-point zero sum.",
    "why": "Let P_d count 12-subsets whose height sum is zero modulo d, and T=binom(25,12). The profile score is 48P_12−12P_6−12P_4−4P_3+3P_2+T. Summed over the 24 CRT directions it equals 576N, where N is the number of 12-point zero sums. Thus N=0 requires some score ≤0; equality must be retained.",
    "compute": "Enumerate nonpositive profiles up to affine height relabeling and prune using lower bounds on compatible partner scores. For each survivor, split each row by horizontal residue r modulo 4 into cells of size c≤3. Run an occupancy DP tracking selected count, height sum modulo 12, horizontal sum modulo 4, and width min(2,Σk(c−k)), where k points are selected from a cell. Reject a branch as soon as state (12,0,0,2) is reachable: within each cell the horizontal residues modulo 3 are distinct, so total width ≥2 attains every residue modulo 3. For refinements not rejected, enumerate actual point sets and compute the exact integer coefficient [z^12 X^0]∏(1+zX^s) in the group ring of C₁₂². Report a counterexample only with its 25 coordinates and independently verified coefficient zero."
  }
}
