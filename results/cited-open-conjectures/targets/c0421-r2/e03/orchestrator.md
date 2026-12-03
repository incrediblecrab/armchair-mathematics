{
  "action": "extremes",
  "reason": "The ten selected primes all had fewer root incidences than nonresidues. An unfiltered scan can test whether that shortage persists and distinguish it from coverage lost to repeated hits.",
  "hypothesis": {
    "idea": "Test the stronger inequality S < n, where n = (p−1)/2 and S counts all pairs (c,r) with c a nonresidue and Q_r(c) = 0 modulo p.",
    "why": "A counterexample needs at least n incidences. If D counts distinct nonresidues hit, then n−D = (n−S) + (S−D): the first term measures the incidence shortage and the second counts repeats.",
    "compute": "For every odd prime p ≤ 5000, use the exact Q_r recurrence to count hits per nonresidue through row n. Record S and D, rank primes by both S/n and D/n, and retain every case with S ≥ n for row-level inspection. This also closes the 4000–5000 range gap. If D = n, save one vanishing row per nonresidue and independently verify that the full row product has zero remainder modulo Y^n+1."
  }
}
