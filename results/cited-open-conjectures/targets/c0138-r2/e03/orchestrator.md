{
  "action": "extremes",
  "reason": "Search the uncapped-radicand regime by the precision a witness requires. This goes beyond the earlier defect and degree caps without relying on another abc catalogue.",
  "hypothesis": {
    "idea": "Prioritize small H = q³p^(s+3). Every witness requires (p/q)^s to lie within (2/H)^(1/3) of an integer, so small H is where the required coincidence is least restrictive.",
    "why": "Writing U = kq^s, a hit gives D³p³U < q^(3s−3) and D < U. Hence p^s < 2U and (D/q^s)³ < 2/H. Also Dp < q^(s−1), so k must be the unique nearest integer to (p/q)^s. This is an exact filter; using it to prioritize the search needs no assumption about fractional parts.",
    "compute": "Exhaust H ≤ 2^120 first, then extend by dyadic shells as budget permits. Enumerate coprime 2 ≤ q < p and s ≥ 4, pruning by p^(s+3) < 2q^(3s−3). Compute k by exact nearest-integer division of p^s by q^s; require k ≥ 2, gcd(p,k) = 1 and D > 0. Test M² > (Dpkq)³ exactly. For a hit, return the integers on both sides and certify convergence. Otherwise report the largest completed H and the best exact ratio with c > 10^12, separately from the known near miss."
  }
}
