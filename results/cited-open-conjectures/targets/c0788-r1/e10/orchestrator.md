{
  "action": "deepen",
  "reason": "The evidence favors the conjecture at the tested exponents. At the untested exponent n=16, a finite family contains the known 32-point two-row core but allows its pairs to change direction without losing the obstruction to zero sums made of whole pairs.",
  "hypothesis": {
    "idea": "Let B=C₈×{0,1} in C₈². For each b in B choose a disjoint pair P_b in C₁₆² with sum 2b and nonzero difference of order two. Test whether any resulting 32-point core extends to an avoiding 33-point set.",
    "why": "Eight whole pairs cannot sum to zero: their labels would be eight distinct elements of B summing to zero in C₈². The height forces all eight into one row, whose horizontal sum is 4 modulo 8. This leaves only selections that split pairs to test in the core.",
    "compute": "For each b enumerate P_b={r,r+8d}, with d in {(1,0),(0,1),(1,1)} and r≡b−4d modulo 8. The four lifts of r give two unordered pairs per direction, hence six choices per label. Reject overlaps and prune a branch as soon as its exact subset-sum DP has D₁₆(0)>0. For every surviving core test all outside w for D₁₅(−w)=0. Report a counterexample only with the 33 distinct coordinates and an independent recomputation of D₁₆(0)=0; an exhaustive miss excludes only this family."
  }
}
