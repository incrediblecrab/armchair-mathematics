{
  "action": "deepen",
  "reason": "A bounded-modulus search can cover every N, not just N = 57. Each modulus then yields either an exact counterexample or a complete exclusion.",
  "hypothesis": {
    "idea": "Test every primitive square residue and every starting root for q ≤ 10000. No block of 10ρ(q) or more hits can win for q ≠ 24, where ρ(q) is the number of square roots of 1 modulo q.",
    "why": "Divide the roots by their common gcd and take q to be the gcd of their square differences. Their common residue is then a unit, so it has exactly ρ(q) roots per period. A winning block of m roots has root span L ≤ √(qW) < m√(3q/8), since W < b_m < 3m²/8. Counting roots by periods gives m ≤ ρ(q)(1 + L/q). The prime-power formula for ρ gives ρ(q)√(3/(8q)) ≤ 2/√5 for q ≠ 24: the maximum occurs at q = 120. Thus m < ρ(q)/(1−2/√5) < 10ρ(q). The log already excludes q = 24.",
    "compute": "For each q, bucket the roots 0 ≤ x < q by x² mod q, keeping unit residues. From every starting root, extend its sorted bucket periodically and test 5 ≤ m < 10ρ(q) using the exact integer inequality x_m²−x_1² < q b_m. On a hit, report N = b_m, a = x_1², q, and all m square indices against the benchmark count m−1. Otherwise report the largest contiguous modulus range fully excluded."
  }
}
