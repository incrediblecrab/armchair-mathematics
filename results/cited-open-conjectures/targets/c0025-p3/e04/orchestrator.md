{
  "action": "team",
  "reason": "The Tits line action is the only known equality case. Its remaining maximal stabilizers can be screened cheaply, while two independent searches can test actions the previous round did not cover.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a remaining maximal action of the Tits group; the degree-2457 parabolic action of ³D₄(2) or an internal-node parabolic of F₄(2); and a nonsingular-line action of PSU_d(q) with gcd(d,q+1)>1.",
    "why": "The exceptional actions named here are not the endpoint or degree-819 actions already counted. In the unitary family, determinant conditioning can lower the proportion, and testing only d=q+1 does not capture its effect at other multiples of a common divisor.",
    "compute": "For each remaining Tits stabilizer, sum ambient class sizes for absent element orders; a subtotal of at least 4,921,344 rules it out. Use verified class fusion for any survivor. For the exceptional parabolics, compute the coset permutation character and sum 1/|C_G(c)| over classes where it vanishes. For PSU, run the determinant-marked cycle index over prime powers q≤9 and 3≤d≤12 with gcd(d,q+1)>1, skipping nonsimple and already tested pairs. Verify any strict hit by giving the stabilizer, exact derangement count D, and positive integer 89|G|−325D."
  }
}
