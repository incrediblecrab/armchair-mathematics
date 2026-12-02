[
  {
    "idea": "An isolated exception may occur among 2 ≤ n ≤ 1,000,000, near the known miss at n = 1. Test this interval directly from P.",
    "why": "The paper proves eventual representation but gives no numerical cutoff. A direct search covers every n in the interval without relying on the reduction to a quadratic form.",
    "compute": "Set A(j)=j(5j+1)/2 and S_B={A(j): |10j+1| ≤ isqrt(40B+1)}, with B=1,000,000. Since 40A(j)+1=(10j+1)^2, this includes every relevant negative and positive j. Use bitset shifts to form S_B+S_B, then shift that sumset by each 2s for s in S_B and take the union.",
    "progress_signal": "Bit 1 must be clear. For any other clear bit n ≥ 2, report n and independently certify that (S_n+S_n) ∩ {n−2s : s in S_n, 2s ≤ n} is empty. If none is clear, the entire interval is certified."
  },
  {
    "idea": "Look for t=2p with unusually small class number, where every three-square representation has all coordinates congruent to ±2 modulo 5.",
    "why": "For t ≡ 2 mod 5, a three-square triple either has exactly one coordinate divisible by 5 or has all three congruent to ±2. If W counts triples of the latter kind, Gauss's formula and coordinate symmetry give 3r_f(t)=12h(−4t)−W for squarefree t. A small class number means fewer triples must be accounted for.",
    "compute": "Take the first 32 primes p > 10^7 with p ≡ 11 mod 20 and Legendre symbol (−8p/ℓ)=−1 for ℓ=3,7,13,17. These conditions exclude those ℓ as factors of leading coefficients of reduced forms. Compute h(−8p) by enumerating reduced primitive binary forms [a,2j,c] via ac=j²+2p, using the standard boundary tie rule. For the eight smallest class numbers, enumerate sorted positive triples of norm 2p with coordinates ±2 mod 5; weight each by eight times its number of distinct permutations to obtain W.",
    "progress_signal": "The excluded control t=22 gives h(−88)=2 and W=24 from the single sorted triple (2,3,3). A new equality W=12h gives the counterexample n=(p−1)/10, certified by the reduced-form and triple lists. A positive gap gives the exact representation count after division by three."
  },
  {
    "idea": "Look for a squarefree composite t where a different prime obstruction rules out each possible value of w in t=u²+v²+25w².",
    "why": "The progression t=22+1,067,220k preserves 22 modulo 9, 49, and 121. Thus t−25w² already has an odd valuation at 11 for w=0, at 3 for w=1,2, and at 7 for w=3,4. The same obstructions recur in residue classes of w; the question is whether they and other primes cover the whole finite range.",
    "compute": "For 100 ≤ k ≤ 1100, retain squarefree t. For each 0 ≤ w ≤ isqrt(t)//5, test m=t−25w², which is positive. First mark w blocked by 3, 7, or 11 to odd valuation; factor each remaining m exactly. Reject k as soon as one m has no prime congruent to 3 mod 4 to odd valuation.",
    "progress_signal": "For a surviving k, report n=1+53,361k and, for every admissible w, a prime q ≡ 3 mod 4 with its exact odd valuation in t−25w². By the two-square theorem and Proposition 7.1, complete coverage certifies nonrepresentation; even one uncovered w rules out that candidate."
  }
]
