{
  "action": "deepen",
  "reason": "Target unrestricted n=8198. Combining the primes 8191 and 2 forces the first and last eight bits to zero, a stronger starting point than the three zeros from the 4099 stride alone.",
  "hypothesis": {
    "idea": "Every degree-at-most-8194 profile at n=8198 is constant. Use the forced zero tails to seed a reflected-pair sieve without assuming reflection symmetry.",
    "why": "Normalize F(0)=0. Order 8198 modulo 4099 forces F(4099)=F(8198)=0. The order-8197 stride masks modulo 1171 are palindromes at shifts 0 and 1, so F(8197)=F(1)=0. Put D(k)=F(8191+k)-F(k) for 0≤k≤7. Order 8195 modulo 8191 gives Δ⁴D=0 at all four shifts, exactly since |Δ⁴D|≤16. Thus D is cubic at most. Writing Δ_s for a step-s difference, Δ₂²Δ₃D=12Δ³D has magnitude at most 8, forcing Δ³D=0. Now Δ₃²D=9Δ²D has magnitude at most 4, and Δ₇D=7ΔD has magnitude at most 2. Hence D is constant; D(0)≥0≥D(7) makes it zero. Finally, order 8195 modulo 2 factors as (1+E⁸¹⁹²)(1+E)³ for the shift E. On these windows D=0 lets E⁸¹⁹² act as E, giving F(h+4)=F(h) for h=0,…,3. Since F(0), F(1), F(6), F(7) are zero, both eight-bit tails vanish.",
    "compute": "Sieve H(k)=F(k)+F(8198−k) with even moments for primes 8191≥p>4099. Retain the palindrome constraints H(1171i)=H(1171i+1) for i=0,…,3 and the order-8196 stride masks at all three shifts. Filter center completions by exact M₀ and M₂ before orienting any H=1 pairs using M₁ and M₃. For a nonconstant survivor, output its support and exact forward differences certifying its degree; claim exclusion only if every branch is exhausted."
  }
}
