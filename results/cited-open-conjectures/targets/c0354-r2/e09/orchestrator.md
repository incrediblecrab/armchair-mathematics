{
  "action": "deepen",
  "reason": "The one-layer-per-rank bound does not apply to a union of incomparable layers at the same rank. Four prefix cuts let us test such unions without double-counting, while cuts at 14 and 16 keep both maximizing products available as controls.",
  "hypothesis": {
    "idea": "At (n,p,q)=(30,2,2), a union of five-block count profiles beats M=170532508. Start with consecutive block sizes (12,2,2,2,12), then vary the two outer cuts while retaining cuts 14 and 16.",
    "why": "The three middle blocks distinguish how sets meet the thresholds of the two optimal splits. A family can retain several incomparable profiles on one rank if they remain compatible with each other and with the other ranks. The earlier pruning allowed only one layer on that rank.",
    "compute": "Use cuts a,14,16,b with 1≤a<14 and 16<b≤29, starting at (a,b)=(12,18). For block sizes d_i, profile u has weight ∏ binom(d_i,u_i). For each pair u,v, including u=v, the exact minima are I=Σ max(0,u_i+v_i−d_i) for common ones and Z=Σ max(0,d_i−u_i−v_i) for common zeros. Discard profiles failing a self-test and seek pairwise compatible profiles (I,Z≥2) of total weight at least 170532509. For a win, return the cuts, retained profiles, both attained minima, exact weight sum, and global product benchmark. For a negative result, distinguish partitions with certified upper bounds from unfinished searches."
  }
}
