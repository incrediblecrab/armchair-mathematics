[
  {
    "idea": "Look for an isolated gap among 2 ≤ n ≤ 10^6, directly in the values of P.",
    "why": "The paper proves eventual representation but gives no numerical cutoff. At small n there are fewer possible summands, and the excluded value n=1 is a known gap.",
    "compute": "Set B=10^6 and A={k(5k+1)/2 ≤ B : k is an integer}, enumerating positive and negative k separately. Form the bitset D of pair sums A+A up to B. Mark every bit in D shifted by 2a for each a in A with 2a ≤ B. This computes the support of P exactly because all summands are nonnegative.",
    "progress_signal": "For any unmarked n>1, list every residual n−2a ≥ 0 and certify that none belongs to D. If only 1 is unmarked, the conjecture holds throughout the tested interval."
  },
  {
    "idea": "Look for t=2p with unusually small class number h(−8p), where every three-square representation misses the lattice of f.",
    "why": "For prime p ≡ 1 mod 10, there are exactly 12h(−8p) ordered signed three-square representations of t. A small total leaves fewer triples to account for. A triple misses f even after permutation exactly when no coordinate is divisible by 5; since t ≡ 2 mod 5, this forces all three coordinates to be ±2 mod 5.",
    "compute": "Take the first 256 primes p ≡ 1 mod 10 above 10^7. Count reduced primitive binary forms of discriminant −8p to obtain h. For the 32 smallest h, compute R=6Σ r₂(t−c²) over positive even c ≤ √t with c ≡ ±2 mod 5, where r₂ counts ordered signed pairs of squares. This counts the missed triples exactly: each has a unique even coordinate, with three positions and two signs.",
    "progress_signal": "R=12h certifies the counterexample n=(p−1)/10; record h and the nonzero (c,r₂) terms. A strict deficit proves representation. The excluded control p=11 gives R=24=12·2."
  },
  {
    "idea": "Search the progression t=22+1067220k for a finite covering of all possible w by two-square obstructions.",
    "why": "The step is 20·9·49·121. For w=0,1,2,3,4, respectively, the primes 11,3,3,7,7 divide t−25w² to valuation exactly one. Thus five choices of w are blocked in advance, without assuming the obstruction extends to larger w.",
    "compute": "For 20 ≤ k ≤ 4096 retain squarefree t, since Theorem 7.4 rules out the rest. For each w from 5 through floor(√t/5), factor t−25w². Discard k as soon as a residual has no prime q ≡ 3 mod 4 of odd valuation: that residual is a sum of two squares.",
    "progress_signal": "Track the longest consecutive run of blocked w. Only a complete table giving an odd-valuation prime for every w from 0 through floor(√t/5) certifies r_f(t)=0 and hence a counterexample n=1+53361k."
  }
]
