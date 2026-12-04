{
  "action": "deepen",
  "reason": "The forced divisor 7 of q gives a sharper test for the rank-13 survivor S: it suffices to isolate two known points on a genus-two curve, rather than determine every rational point on a five-hit shape.",
  "hypothesis": {
    "idea": "Start with T={0,1,11,13,30,45} inside S and the curve C: y²=∏_{i∈T}(t+i). Its six branch points are distinct modulo 7, so C has good reduction there.",
    "why": "If a+iq=x_i² for all i∈T, then t=a/q and y=(∏x_i)/q³ give a finite rational point on C. For a primitive realization of S, 7 divides q but not a, so this point must reduce to one of the two points at infinity. If each of those residue disks contains only its known point at infinity, S is impossible.",
    "compute": "Use 2-descent to bound the Jacobian rank. If it is at most one, compute a Chabauty annihilating differential and certify that its reduction is nonzero at both infinities; this proves uniqueness in each disk. If the test is inconclusive, try other six-subsets of S with distinct residues at p=7, 11, or 13, all forced divisors of q. Apply each successful certificate to every surviving placement that forces the same prime. Report exclusions separately from any actual winning progression."
  }
}
