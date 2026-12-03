{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The strongest remaining test is whether any prime has enough root incidences to cover all nonresidues, before accounting for repeated hits. The congruence-selected counts do not settle this even through 5000.",
  "hypothesis": {
    "idea": "For every odd prime p ≤ 5000, the total number S of nonresidue root incidences across all permitted rows is strictly less than n = (p−1)/2.",
    "why": "S < n guarantees a survivor. If S ≥ n, the prime is not yet a counterexample: the decisive statistic is D, the number of distinct nonresidues hit.",
    "compute": "Scan every odd prime p ≤ 5000 without stopping at the first survivor. For each nonresidue c, use the stated recurrence to count its vanishing rows k(c). Record S = Σk(c) and D = #{c : k(c) > 0}. Report every prime with S ≥ n and the exact extrema of S/n and D/n separately. Retain a survivor c and its nonzero Q-product for each prime in the (4000,5000] coverage gap. If D = n anywhere, independently verify that ∏_{r=0}^n Q_r(Y) has zero remainder modulo Y^n+1 over F_p."
  }
}
