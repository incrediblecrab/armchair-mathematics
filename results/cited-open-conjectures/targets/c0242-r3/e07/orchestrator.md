{
  "action": "deepen",
  "reason": "At 8266, the prime 4133 gives an exact constraint beyond the three equal bits: the two open halves must contain the same number of ones. This couples every reflection difference to the endpoint and midpoint joins.",
  "hypothesis": {
    "idea": "Use the equal-count constraint and three further congruences to exhaust unrestricted profiles at n=8266, the first remaining gap in this search.",
    "why": "Put p=4133 and normalize F(0)=F(p)=F(2p)=0. For 1≤k<p, define D_k=F(k)−F(2p−k) and S_k=F(k)+F(2p−k). The paired binomial weights are equal, and (−1)^k C(2p,k)/p ≡ −2/k mod p. Dividing the four centered moment equations by p before reducing gives ΣD_k ≡ Σk²D_k ≡ ΣS_k/k ≡ ΣkS_k ≡ 0 mod p. Since |ΣD_k|≤p−1, the first equation is an integer equality.",
    "compute": "Join F(8263+t)=F(t) for t=0,1,2,3 with the rows for ℓ=4129,4127. For r=8263−2ℓ and H(u)=F(u)−2F(ℓ+u)+F(2ℓ+u), enforce Δ^r H(t)=0 exactly: it vanishes mod ℓ and its magnitude is at most 2^(r+1)<ℓ. Branch on the surviving bit pairs using exact count balance and Σk²D_k mod p for pruning. Handle D=0 separately with the S constraints and exact even moments. Accept only an explicit nonconstant profile with four recomputed integer moment zeros; claim exclusion only if both branches exhaust."
  }
}
