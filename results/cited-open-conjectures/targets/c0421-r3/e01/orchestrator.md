{
  "action": "extremes",
  "reason": "The key statistic is how many nonresidues survive all indices at once. An exhaustive sweep can detect a small counterexample and identify the primes closest to failure.",
  "hypothesis": {
    "idea": "Search for a prime with zero survivors, and use unusually small survivor fractions to identify prime families worth testing farther.",
    "why": "Counting roots separately for each index can overstate coverage because the same nonresidue may vanish at several indices. Recording its first vanishing index measures coverage exactly and supplies a certificate if coverage is complete.",
    "compute": "For every odd prime p <= 2000, enumerate 1 <= c < p with c^((p-1)/2) = -1 mod p. Set H_0 = H_1 = 1 and iterate H_(r+1) = (2r+1)c^(r mod 2)H_r - r^2 H_(r-1) mod p through index (p-1)/2. The Legendre recurrence gives H_r = r! Q_r(c), and r! is invertible throughout this range. Record the first zero index for each c, or mark it as a survivor. If no c survives, return p and the full list of (c,r) witnesses. Otherwise report the smallest survivor fractions by dyadic prime range and test any recurring congruence pattern among the minima on larger primes."
  }
}
