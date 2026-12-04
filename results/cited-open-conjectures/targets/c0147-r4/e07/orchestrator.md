{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The size-14 scan covered every pair but only two values of k; the all-k method covered only two pairs. A single packed interpolation at size 10 can test every dominated pair over the entire range of k.",
  "hypothesis": {
    "idea": "Every normalized Schur coefficient at size 10 is nonnegative for every positive integer k.",
    "why": "Write A=Σ arm(c) and H=Σ(leg(c)+1). Simultaneous inversion in (2.1) preserves monic P_μ, so (1.1) gives B(q,t)=(-1)^10 q^A t^H B(1/q,1/t). Since B is a polynomial, deg_q B≤A≤45. Thus B(q,q^46) encodes every bivariate coefficient without collisions.",
    "compute": "Recover all size-10 numerators by exact packed interpolation, sharing each Gram factorization across shapes. For each μ set R=A+1. Check 1≤k<R by exact division. For k≥R write d=hk+r, 0≤r<k, and use the exact binomial-sum formula from the log. At each fixed r<R, test forward differences in k−R; for r≥R, use the independent variables r−R and k−r−1. Nonnegative differences certify the region. A negative difference is not a counterexample: report one only after verifying an explicit negative [q^d] at integer μ,λ,k,d."
  }
}
