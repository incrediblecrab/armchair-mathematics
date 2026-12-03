{
  "action": "deepen",
  "reason": "The 19-cell, b=33 stratum is the next frontier. Its half-capacity loses at most one unit, and a single feasible margin pair can certify many possible loss locations at once.",
  "hypothesis": {
    "idea": "Every cap matrix in this stratum admits an even 96-term witness, including after arbitrary cellwise +8 twists.",
    "why": "Write H=2B+1_S on the 19-cell support S. The actual half-capacity is H or H−e_d. For any feasible 48-term margin pair R,C in H, reducing cell d preserves feasibility exactly when d lies in no tight rectangle I×J satisfying R(I)+C(J)=48+H(I,J). Thus intersecting the unions of tight rectangles across margin pairs gives exactly the loss locations that kill every even witness.",
    "compute": "Skip B_d=0: deleting d gives the closed 18-cell b=33 half-capacity. For the remaining locations, enumerate 48-term row and column margins congruent mod 8 to multiples of (−1,1,1,1,−2), stopping when the intersection is empty. Reuse each successful pair across assignments: any surviving H−e_d must violate at least one rectangle inequality for that pair. If a location survives every pair, test compatible original caps and twists with unrestricted parity; only an exact N_96=0 for an explicit sequence is a counterexample."
  }
}
