{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. One surviving nonresidue settles a prime exactly, so searching for witnesses can extend the verified range much faster than counting all root incidences.",
  "hypothesis": {
    "idea": "Every unverified odd prime through 131072 has a survivor among its first 16 positive quadratic nonresidues.",
    "why": "Even at the tightest fully scanned prime, one third of the nonresidues survived. The 16-probe cutoff tests whether small witnesses are reliable without mistaking a failed probe set for a counterexample.",
    "compute": "Prioritize p ≡ 3 mod 8 above 8192, then fill the other gaps through 131072. Test nonresidues c in increasing order using the exact Q_r(c) recurrence. At the first survivor, record (p,c,∏Q_r(c) mod p) for 0 ≤ r ≤ (p−1)/2. If all 16 probes fail, continue through the remaining nonresidues. Claim a counterexample only with an explicit prime and a verified vanishing row for every nonresidue."
  }
}
