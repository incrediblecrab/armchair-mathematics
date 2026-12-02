[
  {
    "idea": "A second small, isolated omission may exist near the excluded value n=1. Test every n through 1,000,000 directly from P.",
    "why": "The paper proves eventual representation but gives no numerical cutoff. A direct search checks the most plausible range without relying on the reduction to a quadratic form.",
    "compute": "Set N=1,000,000 and A(k)=k(5k+1)/2. Form S={A(k)≤N : 2k²≤N}; this is exhaustive since A(k)≥2k² for integral k. Let B have precisely the bits in S set. Compute C as the bitwise OR of B shifted left by a for a in S, then D as the OR of C shifted left by 2a for a in S, truncating above N. Bit n of D records exactly whether n=2A(x)+A(y)+A(z).",
    "progress_signal": "Bit 1 must be clear. For any other clear bit n>1, certify the omission by listing the empty intersections S ∩ (n−2a−S) for every a in S with 2a≤n. If only bit 1 is clear, the conjecture holds through N."
  },
  {
    "idea": "Look for a squarefree t=2p with the same local square classes as the known miss t=22, but an unusually small class number.",
    "why": "Take primes p≡11 mod 40, so t≡22 mod 80. There are exactly 12h(−8p) signed, ordered three-square representations of t. Modulo 5, their coordinate squares are either (0,1,1) up to permutation or (4,4,4). Only the first type gives an f-representation. A small class number means fewer representations that must all land in the second type.",
    "compute": "For the first 128 such primes above 10,000,000, compute h(−8p) exactly by counting reduced binary quadratic forms. Take the 16 smallest class numbers. For each, enumerate 0<a≤b≤c with a²+b²+c²=2p and a,b,c each congruent to ±2 mod 5: loop over a,b and test c by integer square root. Restore all signs and distinct permutations to obtain the exact count B of the second type.",
    "progress_signal": "The exact gap 12h(−8p)−B equals 3r_f(2p), since a triple of the first type has exactly one coordinate divisible by 5. The excluded control p=11 gives gap zero: (2,3,3) accounts for all 24 triples. A new zero gives the counterexample n=(p−1)/10."
  },
  {
    "idea": "Search a squarefree composite family engineered to block the first nine possible values of |w| in t=u²+v²+25w².",
    "why": "For t=22702+2134440k, the residual t−25w² is 6 mod 8 for w=0,4,8. It has valuation exactly one at 3 for w=1,2,7, at 7 for w=3, and at 11 for w=5,6. These obstructions persist because the step is divisible by 8, 9, 49 and 121. None of those residuals is a sum of two squares.",
    "compute": "Test 100≤k<10100, keeping squarefree t with composite t/2. For each w from 9 through floor(sqrt(t)/5), factor t−25w² exactly. Stop on the first residual in which every prime congruent to 3 mod 4 has even valuation; by the two-square theorem this proves representation. Otherwise retain one odd-valuation prime per residual.",
    "progress_signal": "Track the least successful w, not just how many initial slices fail. Only exhaustion of the full w-range certifies a counterexample: output k, n=(t−2)/20, and the obstruction for every w. The nine forced failures alone do not count."
  }
]
