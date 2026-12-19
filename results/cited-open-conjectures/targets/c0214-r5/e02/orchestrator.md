{
  "action": "deepen",
  "reason": "A long first-row extension escapes the width-13 search while introducing only one parameter. Its linear coefficient has a polynomial sign test, so each base shape can be checked at every extension length rather than up to an arbitrary cutoff.",
  "hypothesis": {
    "idea": "A connected base shape P=λ/μ with a small positive linear coefficient may acquire a negative one when λ₁ is replaced by λ₁+a. Start with (13,12,11,10,9,8,7,6,5,3,1)/(4,2), then test other small-linear-term bases with a nonempty first row.",
    "why": "The a new cells form a chain attached only above the old first-row endpoint u. Conditional on u having label v in {1,…,t}, this multiplies the filling count by binom(t−v+a,a). Thus the whole infinite family is accessible from marked counts on P alone.",
    "compute": "Let b_ij count surjective weakly increasing fillings of P with labels 1,…,i+j+1 and u labeled i+1. Compute these by strict ideal chains, recording the step when u enters. Choosing the i labels below v and j above v, then summing over v by Vandermonde, gives F_a(t)=Σ b_ij binom(a+j,j) binom(t+a,a+i+j+1). Hence [t]F_a=Σ b_ij (−1)^(i+j) (i+j)!/j! divided termwise by (a+j+1)⋯(a+j+i+1). Multiply by the positive denominator (a+1)⋯(a+|P|) and use exact polynomial root isolation to test every integer a≥0. For a negative hit, independently certify the explicit extended shape by its strict-chain counts and their signed rational sum."
  }
}
