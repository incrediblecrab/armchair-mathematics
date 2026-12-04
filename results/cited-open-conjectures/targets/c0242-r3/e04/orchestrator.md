{
  "action": "deepen",
  "reason": "8247, 8252, and 8253 are the first gaps. All three admit exact integer constraints on their end layers; in the latter two, the same argument links the ends to layers one-third of the way across. Excluding all three would extend continuous coverage through 8255, not prove the conjecture.",
  "hypothesis": {
    "idea": "Joining these short exact constraints on the Boolean profile before folding by reflection will constrain enough layers for the existing moment search to finish.",
    "why": "Write Δ_s F(k)=F(k+s)−F(k) and n−3=ap+r. A counterexample satisfies Δ_1^r Δ_p^a F(t)≡0 mod p for t=0,1,2,3, since Δ_1^p≡Δ_p mod p. The absolute value is at most 2^(a+r−1), so the congruence is an integer equality whenever that bound is below p. This holds for p=8243 and 8237 in all three dimensions. In particular, at n=8247, F(t+8243)−F(t) is constant for t=0,…,4. At n=8252 and 8253, p=2749 gives a=3 and r=2 or 3, respectively.",
    "compute": "Enumerate the allowed assignments for these short equations and join them on shared Boolean layers. Pass the compatible assignments to the end/center sieve and largest-nonzero-index search, handling reflection-symmetric profiles separately. For any survivor, recover the full nonconstant binary profile and evaluate Σ_k (−1)^k C(n,k) k^j F(k) exactly for j=0,1,2,3. Count an exclusion only if every branch is exhausted."
  }
}
