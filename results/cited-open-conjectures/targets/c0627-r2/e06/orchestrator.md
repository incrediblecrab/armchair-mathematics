{
  "action": "deepen",
  "reason": "Test ten-point supports at q=9, r=k=5, starting with B=1. The 473 known nine-coordinate kernel classes give at most 473·243=114,939 extensions before deduplication, and the first witness test needs only 11 cap patterns per kernel.",
  "hypothesis": {
    "idea": "Every spanning ten-point sequence of length 85 with exactly one full nine-copy block has a 45-term zero sum.",
    "why": "Shorten the reduced rank-four kernel at a nonzero coordinate. The shortened kernel L has rank three on nine coordinates; restoring the tenth amounts to adjoining (u,1), where sum(u)=-1 mod 3 and u is taken modulo L. This gives 243 extensions per class without excluding repeated points modulo 3. For B=1 the deficits d_i=8-c_i sum to four, so the caps floor(c_i/3) are all two except possibly one cap of one.",
    "compute": "Deduplicate the extensions and test all 81 residues z=3v for a witness x=[Wz]_9 with x≤c and sum(x)=36 or 45. Expand only failed cap patterns to exact deficits. For each survivor, test the 40 projective directions over their 243 possible shifts; if no direction covers every shift, enforce compatibility through one common lift matrix X. For each surviving lift and each placement j of the full block, reconstruct the points and check all 9^4 residues against the actual multiplicities m=c+9e_j. Report a counterexample only with explicit points, multiplicities and exact indexed coefficient zero."
  }
}
