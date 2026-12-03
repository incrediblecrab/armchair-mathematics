{
  "action": "extremes",
  "reason": "An exact scan in increasing prime order can find the smallest counterexample. If none appears, the fraction of nonresidues that survive measures how close each prime comes to failure.",
  "hypothesis": {
    "idea": "Look for a prime where the zero sets of the allowed Q_r cover all quadratic nonresidues.",
    "why": "Coverage is exactly the negation of the conjecture. Recording the first vanishing index for each nonresidue gives a certificate without any polynomial factorization.",
    "compute": "Scan odd primes p <= 2000. Put n=(p-1)/2 and enumerate c with c^n=-1 mod p. Start with Q_0(c)=Q_1(c)=1 and use (r+1)Q_{r+1}(c)=(2r+1)c^(r mod 2)Q_r(c)-rQ_{r-1}(c) for 1<=r<n. Record the first zero or mark c as surviving. For the first prime with no survivors, return the full (c,r) table and independently verify that X^n+1 divides the product of Q_0 through Q_n in F_p[X]. Otherwise report the primes with the lowest surviving fractions."
  }
}
