{
  "action": "deepen",
  "reason": "At n=8195, reflection-symmetric profiles are already excluded. To exclude every remaining profile, it suffices to rule out one nonzero ternary relation; there is no need to enumerate both bits of each reflected pair together.",
  "hypothesis": {
    "idea": "The only d_k∈{−1,0,1}, 0≤k≤4097, with d_0=⋯=d_4=0 and Σ d_k v_k=(0,0) is zero, where v_k=(−1)^k C(8195,k)(1,k(8195−k)).",
    "why": "Set d_k=F(k)−F(8195−k). The vector equation is exactly the two even centered moment conditions. The five initial zeros are forced: the vanishing order-8192 differences give F(i+8192)=F(i) modulo 2 for i=0,…,3, hence exactly. They also make the order-8191 differences constant. Since 8191 is prime, F(i+8191)−F(i) is therefore constant modulo 8191 for i=0,…,4, hence exactly. Together these make F(0),…,F(4) a Boolean arithmetic progression, necessarily constant, with the same value at the reflected sites.",
    "compute": "Precompute the integer span L_k of v_k,…,v_4097 by backward Hermite normal form. Enumerate trits with first nonzero sign positive; retain a partial sum through k only if its negative belongs to L_{k+1}. Across long gaps between effective filters, match half-block sums modulo the tail lattice. If a nonzero relation survives, it is not yet a counterexample: fix its unequal pairs, solve the two odd moment equations on the remaining equal pairs, and report a profile only after checking all four integer moments exactly."
  }
}
