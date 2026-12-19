{
  "action": "deepen",
  "reason": "The unrestricted searches at n=8252–8255 each admit a 15+15 split at prime 4111. The four rows have different central window lengths, but the order-8252 identity leaves at most 30 unknown central bits on every row.",
  "hypothesis": {
    "idea": "Use the order-8252 identity to connect each surviving end assignment to the center, then test whether further prime constraints force a constant central block.",
    "why": "Write n=8252+t, 0≤t≤3. Since 8252=4·2063, the order-8252 difference modulo 2063 has coefficients (1,−4,6,−4,1) at stride 2063. The positive and negative subset sums coincide only at 0 and 8, so F(s)=F(s+2063)=⋯=F(s+8252) for 0≤s≤t. At 4111, n−3=2·4111+27+t, so the four windows use 31+t central bits starting at 4111. The ties fix t+1 of them, starting at 4126, from the left end.",
    "compute": "Normalize F(0)=0 and sieve end assignments. Enforce all five-way ties and, for t≥2, the stride-4127 triple ties from order 8254. For each surviving assignment, join the two halves of the free central bits on all four W_s residues modulo 4111. Keep each match with its originating ends and continue with the least-exposing eligible primes. Close branches that force [3137,N−3137] constant on the odd row N using the existing B<1 bound. Report a counterexample only with an explicit nonconstant profile and all four integer W_s exactly zero."
  }
}
