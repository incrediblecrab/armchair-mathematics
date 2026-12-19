{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. On the untested squarefree branch 3∣t, a denominator-11 rotation could exclude six of the eleven residue classes of t at once, with an exact certificate independent of the search cutoff.",
  "hypothesis": {
    "idea": "For squarefree t=20n+2 divisible by 3, omission forces the Legendre symbol (−t/11) to be −1. Under omission, every three-square vector v must satisfy v≡2b mod 5 and v≡±b mod 3 for the same sign vector b.",
    "why": "Consider the norm-11 quaternion rotation with numerator A(x,y,z)=(9x+2y+6z,2x+9y−6z,−6x+6y+7z). Up to overall sign, its four images of sign vectors are (17,5,7), (5,17,−7), (13,−13,−5), and (1,−1,−19). The first three have a zero coordinate mod 5; the last has different sign axes mod 3 and mod 5. Division by 11 preserves both tests. Thus whenever a signed-permutation conjugate of A/11 is integral on v, its image contradicts omission.",
    "compute": "Verify AᵀA=121I, enumerate its signed-permutation conjugates, and tabulate their kernels on all 11³ residue vectors. Check that every nonzero v with −v·v zero or a square mod 11 lies in at least one kernel; squarefreeness excludes v≡0 when 11∣t. Report exact coverage by norm residue. Then apply the same synchronized-axis test to norm-p rotations for primes 7≤p≤199, retaining only exclusions with complete finite-field certificates."
  }
}
