{
  "action": "deepen",
  "reason": "Use all 13 hits to force the infinity disk, even though only six define the genus-two curve. At 11, for example, seven distinct hit residues force infinity: a translate of the squares or nonsquares, including zero, has only six residues. This opens good primes beyond 7 without requiring a new curve for each mask.",
  "hypothesis": {
    "idea": "A rank-one sextuple can exclude additional length-57 masks at good primes where the sextuple alone does not force infinity.",
    "why": "Write x=a/q. If x is p-integral, the nonzero residues of x+i at hit indices all have the same quadratic character, since ratios of nonzero hit terms are rational squares. Thus the entire hit mask modulo p must fit in a translate of a scalar multiple of the squares, including zero. If no translate fits, a progression point must reduce to one of the two infinities. A Chabauty differential nonvanishing there isolates the known infinity in each disk.",
    "compute": "Use one explicitly regenerated mask pool. For primes 11 through 31, precompute which masks fail the translate test. Rank sextuples by the number of such uncovered masks containing them, using only primes where their six indices are distinct. For the best candidates, certify the Jacobian rank bound and compute a primitive annihilator (u+vx)dx/y; count an exclusion only if v is a p-adic unit. Record the sextuple, prime, descent and differential certificates, and deduplicated coverage within that same pool."
  }
}
