{
  "action": "extremes",
  "reason": "The smallest survivor fraction so far was 2/6 at p=13. Neither terminal-rank coverage nor two early zeros predicted near-failure. Measure the actual margin across all ranks and extend the prime search without either filter.",
  "hypothesis": {
    "idea": "A counterexample requires both high root incidence and little enough overlap that every nonresidue is hit.",
    "why": "Let h(c) count vanishing ranks at nonresidue c, I=Σh(c), and D=Σmax(h(c)−1,0). With m=(p−1)/2, the survivor count is exactly m−I+D. This distinguishes a shortage of roots from repeated hits on the same roots.",
    "compute": "For every odd prime p≤4096, compute I, D, and the survivor fraction by the exact recurrence; report the minimum fraction in each dyadic band and whether I≥m there. For 4096<p≤100000, test every prime, stopping at its first certified survivor. If a prime exhausts all nonresidues, record one vanishing rank per nonresidue and independently verify every entry by coefficient extraction."
  }
}
