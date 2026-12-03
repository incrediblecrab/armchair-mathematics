{
  "action": "deepen",
  "reason": "The first upper-edge overlap has an exact worst case: at deficit k+s with 0≤s<k, only k=s+1 needs testing. This can rule out the whole band for a fixed r or produce an explicit counterexample.",
  "hypothesis": {
    "idea": "For λ=(2r+1,r+1,r−2) and μ=(r+1,r,r,r−1), search the deficits 2s+1 at k=s+1, starting with r=4,…,10.",
    "why": "Set B_i(t)=t^(3r)[z^μ]Δ_(1/t)(z)([q^i]J_λ(z;q,t))/(1−t)^(4r). The dominance bound limits the negative t-powers from extraction to 3r, so inversion gives [t^(D−k−s)]C(k)=[t^(k+s)]B_0+[t^s]B_1. The logged formula for B_0 has nondecreasing coefficients: each summand has a nonnegative numerator and a positive power of 1−t in the denominator. Thus the sum is minimized at k=s+1 for each fixed r,s.",
    "compute": "Obtain [q]J by differentiating the hook product and the monic Macdonald polynomial at q=0. The latter derivative is the strictly lower Hall–Littlewood projection of p₁∂P_λ(t)/∂p₁, computable by one-box Pieri. For each r, test H_r(s)=[t^(2s+1)]B_0+[t^s]B_1 for all s≥0: both denominators divide (1−t)^(4r), so check the finite prefix and determine the sign of the eventual polynomial exactly. Independently verify any negative by direct basis conversion at k=s+1 and d=(s+1)N+n(μ)−2s−1."
  }
}
