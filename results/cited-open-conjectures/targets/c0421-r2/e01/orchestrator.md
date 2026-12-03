{
  "action": "extremes",
  "reason": "A counterexample requires covering every nonresidue; one survivor rules out a prime. Exact survivor counts for small primes will show where coverage comes closest before we target any prime family.",
  "hypothesis": {
    "idea": "Look for a prime with zero survivors, starting with a complete census for odd primes p ≤ 1000.",
    "why": "Both the survivor count and the indices responsible for unusually high coverage can be measured directly from the definitions, without assuming independent roots.",
    "compute": "Set m=(p-1)/2 and enumerate c with c^m=-1 mod p. For each c start q_0=q_1=1 and compute (r+1)q_{r+1}=(2r+1)a q_r-r q_{r-1} mod p for 1≤r<m, where a=c for odd r and a=1 for even r. This is the Legendre recurrence after removing the odd power of x, so q_r=Q_r(c). Record the first zero index for each c, or mark it as a survivor. If a prime has no survivors, return p and the full c-to-r certificate for independent verification. Otherwise rank primes by survivor fraction and inspect which indices account for the lowest fractions."
  }
}
