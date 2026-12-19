{
  "action": "deepen",
  "reason": "A counterexample requires at least m root incidences, where m=(p−1)/2. Every tested prime p≡7 mod 8 fell below that threshold, but this progression has the shortest incidence survey. Extending it tests a necessary condition for failure.",
  "hypothesis": {
    "idea": "For primes p≡7 mod 8 beyond 4096, the total incidence count I remains below m. If this bound fails, repeated hits may still prevent coverage.",
    "why": "The existing maximum was I/m=60/83 at p=167. Counting hits per nonresidue distinguishes a failure of the incidence bound from a failure of the conjecture.",
    "compute": "Scan primes p≡7 mod 8 in increasing order for 4096<p≤16384. For each c with c^m=−1, use the stated Q recurrence through r=m and record every zero. Report the maximum I/m and the first prime with I≥m, if any, together with its distinct-hit count. If every nonresidue is hit, give one vanishing row per c and independently verify that successive gcd removal from X^m+1 leaves 1."
  }
}
