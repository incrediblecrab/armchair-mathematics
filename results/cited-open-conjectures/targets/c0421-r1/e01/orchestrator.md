{
  "action": "extremes",
  "reason": "The decisive statistic is the number of surviving nonresidues. An exact scan finds the smallest failure in its range or identifies which primes come closest, without assuming the roots behave randomly.",
  "hypothesis": {
    "idea": "Test every odd prime p ≤ 2000, then target any prime families with unusually low survivor fractions.",
    "why": "Writing m=(p−1)/2, the conjecture fails at p exactly when every root of X^m+1 in F_p is a root of some Q_r with r≤m.",
    "compute": "For each c with c^m=−1 mod p, set F_0=F_1=1 and iterate F_{r+1}=(2r+1)c^(r mod 2)F_r−r²F_{r−1} mod p through index m. Here F_r=r!Q_r(c), so the zeros agree exactly. Record the first zero index for each c, or mark it as surviving. Rank primes by survivor fraction. If none survive at a prime, retain the complete (c,r) witness table and independently verify each entry by the defining Legendre coefficient formula."
  }
}
