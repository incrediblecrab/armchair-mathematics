[
  {
    "idea": "At n=8437, allow all 128 profile bits from weight 4155 through 4282 to vary independently. Make each exterior tail constant, but allow the two tails to differ.",
    "why": "Here n=2·4219−1. For every prime q from 4219 to 4283, Lucas's theorem gives C(n,k)=0 mod q whenever n−q<k<q. Descending through these primes exposes at most ten new bits per side at a time; the last prime exposes the entire profile. No reflection or sparsity assumption is needed inside the band.",
    "compute": "Fix the left tail to zero by complementation and try both right tails. At each prime, enumerate the newly exposed left and right blocks separately. Match their four residue vectors for Σ(−1)^k C(n,k)k^r F(k), r=0,1,2,3, against the negative contribution of previously fixed bits. Retain every matching assignment, not just one per vector.",
    "progress_signal": "Record surviving assignment counts by prime and tail choice. For every complete nonconstant survivor, output the 128 bits, tail values, and the four integer window sums S_0,…,S_3. Only (0,0,0,0) certifies a counterexample; exhaustion excludes the entire band family at this n."
  },
  {
    "idea": "Search even n for profiles with exactly five changes of value, rather than five selected weights. The profile may be one on thousands of weights.",
    "why": "Put M=n−1 and let b_1<…<b_5 be the jump positions of D(k)=F(k+1)−F(k). Differencing preserves the deficit since it lowers both grid size and degree by one. The four moment equations for D have a one-dimensional Vandermonde nullspace. Since the jumps alternate signs, the exact criterion is that all b_i have the same parity and all five products C(M,b_i)P_i are equal, where P_i=∏_{j≠i}|b_i−b_j|.",
    "compute": "Take n=8194+30h for 0≤h<8; none is excluded by the prime bound. Fix the first gap to 2 and let each remaining gap range independently over 2,4,…,128. For each gap tuple the P_i are known before choosing a translation. Find every integer root x=b_1 of P_2(M−x)(M−x−1)=P_1(x+1)(x+2), discard out-of-grid roots, then compare the remaining three products exactly. This takes 8·64^3 quadratic tests.",
    "progress_signal": "Count gap tuples surviving each successive product equality. Five equal products give explicit jump positions: start F at zero, toggle at each b_i+1, and report n, the jumps, and all four integer window sums."
  },
  {
    "idea": "Use a Thue–Morse sign across blocks with a freely chosen sign inside each block. Test n=p·2^a−1, starting with p=17, a=9, hence n=8703.",
    "why": "Write k=pb+j and set ε_k=(−1)^popcount(b) v_j, with v_j in {−1,1}. For odd a, reflecting b about (2^a−1)/2 reverses its Thue–Morse sign. Lucas gives C(n,pb+j)=C(2^a−1,b)(−1)^j mod p, while k^r=j^r mod p. Thus all four binomial moments vanish modulo p for every choice of v. The question is whether any choice lifts these cancellations to the integers.",
    "compute": "Use p in {17,19,23,29,31} and a in {9,11}, skipping prime-excluded sizes. Aggregate (−1)^popcount(b) C(n,pb+j)(pb+j)^r over b for each j and r=0,1,2,3 modulo 1000000007. Split the p free signs in half and match opposite four-vectors, requiring at most 2^16 assignments per half. Keep every match and recompute its four moments over the integers.",
    "progress_signal": "The automatic zero modulo p is a control, not a hit. For any integer four-zero match, output (p,a,v), reconstruct F(k)=(1+(−1)^k ε_k)/2, verify nonconstancy, and report its four exact window sums."
  }
]
