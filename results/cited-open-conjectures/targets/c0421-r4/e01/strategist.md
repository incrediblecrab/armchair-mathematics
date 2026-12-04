[
  {
    "idea": "A small prime could lose its last surviving nonresidue by chance. Test every odd prime p ≤ 2048 without an arithmetic filter.",
    "why": "Writing m=(p−1)/2, an independent-uniform heuristic predicts about m·exp(−1/2) survivors. An accidental complete cover is therefore most plausible at small p. At p=13, for example, four of six nonresidues are covered: (c,r)=(2,6),(5,4),(7,4),(11,3).",
    "compute": "Enumerate c with c^m=−1 mod p. Set A_0=A_1=1 and compute A_{r+1}=(2r+1)c^(r mod 2)A_r−r²A_{r−1} mod p through index m. Since A_r=r!Q_r(c) and r<p, record the first zero rank for each c.",
    "progress_signal": "The p=13 run should leave exactly 6 and 8. Report the smallest survivor fraction found; zero survivors gives a counterexample certified by the complete table of (c,r) pairs."
  },
  {
    "idea": "Look for a prime where the terminal rank m=(p−1)/2 already vanishes on an unusually large fraction of the nonresidues.",
    "why": "This rank is arithmetically special: P_m(1−2t)=Σ binom(m,k)²t^k mod p, the Legendre-family Hasse polynomial. For t=(1−√c)/2 with c a nonresidue, t^p=1−t. Counting roots on this specific locus tests whether the special rank actually helps.",
    "compute": "Take the first 64 primes above each of 2^11, 2^12, 2^13 and 2^14. Form Q_m by Rodrigues' formula and compute D_p=gcd(Q_m(X),X^m+1) over F_p. In each band take the four largest values of deg(D_p)/m. For those primes, test the nonresidue roots of (X^m+1)/D_p against ranks below m.",
    "progress_signal": "deg(D_p) is the exact number covered at rank m, not a counterexample by itself. A prime qualifies only if every root of the quotient has a lower zero rank; otherwise a single surviving root rules it out."
  },
  {
    "idea": "Construct candidate primes backwards from simultaneous early zeros at c=−1 and c=−4, rather than scanning primes forwards.",
    "why": "For p≡3 mod 4 both values are compulsory nonresidues. Different ranks can kill them at the same prime: Q_7(−1)=−92 and Q_3(−4)=−23/2 both vanish mod 23. This is a two-value example, not a full cover.",
    "compute": "Fix R=1024. For a=−1,−4 form the exact integer N_a=∏_{r=2}^R (2^r Q_r(a)). Sieve primes 2048<p≤50000 with p≡3 mod 4 dividing gcd(N_{−1},N_{−4}); no unrestricted factorization is needed. The cutoff ensures every seed rank is legal. For each divisor test c=−k² mod p for k=1,…,(p−1)/2, stopping at the first survivor.",
    "progress_signal": "Each retained prime has two certified zeros before the full search starts. The −k² enumerate every nonresidue exactly once, so a zero rank for every k is a complete certificate; no retained divisor rules out this early-zero family in the stated interval."
  }
]
