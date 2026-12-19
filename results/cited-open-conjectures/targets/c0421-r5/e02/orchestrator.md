{
  "action": "deepen",
  "reason": "The previous searches selected primes by congruence or Frobenius profile. A gap-free search ranked by full-range incidence can test the stronger inequality I<m and distinguish its failure from a counterexample to the conjecture.",
  "hypothesis": {
    "idea": "For every odd prime p, the total number I of nonresidue hits, counted with multiplicity across rows 0 through m=(p−1)/2, is less than m.",
    "why": "I<m guarantees at least m−I survivors. If I≥m, repeated hits matter: when I=m, even one nonresidue hit in two rows guarantees a survivor. Thus a failure of the stronger inequality is informative but is not itself a counterexample.",
    "compute": "Test every odd prime p≤8192 without congruence filters. For each c with c^m=−1 mod p, run the stated A_r recurrence through row m, recording its zero count h(c) and first zero row. Rank primes by I/m, where I=Σ_c h(c), and report the maximum and the smallest prime with I≥m, if any. Count survivors exactly as #{c:h(c)=0}. If this is zero, return p and the first-zero row for every nonresidue, independently verifying each listed Q_r(c)=0 from the Legendre polynomial formula."
  }
}
