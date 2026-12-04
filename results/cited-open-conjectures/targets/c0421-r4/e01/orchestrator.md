{
  "action": "team",
  "reason": "Test three possibilities in parallel: a small prime has no survivor; total root incidence is too low to cover all nonresidues; or a special-order element gives a systematic survivor.",
  "hypothesis": {
    "idea": "For each prime, distinguish how many nonresidues are hit from how often they are hit. Focus further searches on primes closest to full coverage.",
    "why": "With n=(p-1)/2 and H(T)=T^n+1, the roots of H are exactly the nonresidues. Thus I_p=sum_{r=0}^n deg gcd(H,Q_r)<n certifies a survivor. If I_p>=n, overlaps matter: H dividing the product of the Q_r is an exact failure certificate.",
    "compute": "1. For every odd prime p<=1000, scan all nonresidues c using A_0=A_1=1 and A_{r+1}=(2r+1)c^{r mod 2}A_r-r^2 A_{r-1}, where A_r=r!Q_r(c) modulo p. Record survivor counts and the first vanishing r for each hit. Retain the full c-to-r table for any failure. 2. Independently compute I_p and deg gcd(H,product Q_r) over F_p for the closest cases, constructing Q_r from the Legendre coefficient formula to cross-check the recurrence. 3. Test candidates c=((1+z)/(1-z))^2 for z of small order in the norm-one group of F_{p^2}, excluding z=±1. These c are nonresidues because their displayed square roots satisfy x^p=-x. Track which orders supply survivors at the closest primes."
  }
}
