{
  "action": "deepen",
  "reason": "At n=8241, the factorization 8238=6·1373 gives an exact central constraint on every unrestricted candidate. It reduces the first central search to 2^16 assignments per surviving outer assignment and also fixes bits near one-third and two-thirds of the row.",
  "hypothesis": {
    "idea": "Use the six-step constraint to grow the center and both ends together at n=8241, rather than extending the ends alone.",
    "why": "Modulo the prime 1373, (1−X)^8238 ≡ (1−X^1373)^6. Thus for each s=0,1,2,3, the seven bits F(s+j·1373) have signed sum zero with coefficients 1,−6,15,−20,15,−6,1. The sum has magnitude at most 32, so it vanishes over the integers. The subset sums of {1,15,15,1} and {6,20,6} intersect only at 0 and 32. Hence all seven bits equal F(s), fixing the central block F(4119),…,F(4122) without assuming reflection.",
    "compute": "For each outer assignment surviving h=8147, start with p=4111. Since 8238=2p+16, the four window equations modulo p use three blocks with coefficients 1,−2,1 convolved with (1−X)^16. The outer blocks are known; enumerate the 16 unfixed bits in [4111,4130], retaining every match. Extend at p=4099,4093,4091,4079 by meet-in-the-middle on the new central strips. At p=4073 only one new bit per outer end is needed; keep the resulting center–end assignments paired through the h=8123 join. Continue toward the odd-row dominance bound. For any complete nonconstant survivor, compute M_0 through M_3 over the integers; if the search stalls, report the surviving blocks rather than an exclusion."
  }
}
