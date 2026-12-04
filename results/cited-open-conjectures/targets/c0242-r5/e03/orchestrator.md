{
  "action": "deepen",
  "reason": "At n=8197, the reported exclusion at 8196 lets us search only for asymmetry. This avoids assigning a common Boolean value to each equal reflected pair, which contributed to the previous frontier blowup.",
  "hypothesis": {
    "idea": "Test whether the two even centered moments alone force F(k)=F(8197−k). A reflected interpolant has even degree, so degree at most 8193 would mean degree at most 8192. Its restriction to 0,…,8196 would then be a nonconstant deficit-four profile, already excluded.",
    "why": "For 0≤k≤4098 put a_k=F(k)−F(8197−k), b_k=(−1)^k binom(8197,k), and z_k=8197−2k. The necessary equations are Σ b_k a_k=Σ b_k z_k² a_k=0. There is also an exact balance constraint: since 8197=2·4099−1 and 4099 is prime, b_k≡1 mod 4099 on this half-grid. Thus Σ a_k=0 or ±4099. The extremes make every a_k the same sign and fail the exact first equation because Σ b_k=binom(8196,4098)≠0.",
    "compute": "Partition by the first nonzero index t and normalize a_t=1 by reflection. For each prime 4099≤p≤8197 with r=8197−p≥t, Lucas reduces the two rows modulo p to indices t,…,r with coefficients (−1)^k binom(r,k) times 1 and (r−2k)². Start with the shortest strips and join ternary blocks on both residues. If nonzero a survive, set e_k=0 where a_k≠0 and e_k=±1 elsewhere; solve Σ b_k z_k e_k=Σ b_k z_k³ e_k=0. Recover F(k)=(1+e_k+a_k)/2 and its reflection with −a_k. Certify a hit with all four exact integer moments; distinguish exhausted t from budget cutoffs."
  }
}
