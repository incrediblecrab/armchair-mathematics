{
  "action": "deepen",
  "reason": "A periodicity bound makes the search exhaustive for each modulus: it covers every progression length, not just a chosen range of N.",
  "hypothesis": {
    "idea": "Look for a short cluster in any unit square class, including classes other than 1. Dividing the roots by their common gcd preserves their normalized span and makes them units modulo the gcd of their square differences.",
    "why": "Let R be the number of roots of 1 modulo q. Each unit square class has R roots per period q, so m consecutive positive roots have normalized square span S at least q·floor((m−1)/R)². The prime-power root counts give q/R² ≥ 15/32 for every q other than 24. Thus for m ≥ 10R, S ≥ (15/32)(9m/10)² > 3m²/8 > b_m. Modulus 24 is already settled in the log.",
    "compute": "Sweep all 1 ≤ q ≤ 10000 except 24, then larger moduli in increasing q/R² order within budget. Group unit roots from one period by square residue. From each starting root x in that period, test consecutive clusters of 5 ≤ m < 10R roots, skipping m whenever the span lower bound is already ≥ b_m. For a hit ending at y, output (N,q,a)=(b_m,q,x²), the m square indices, and both exact counts. If there is no hit, report the fully exhausted modulus range."
  }
}
