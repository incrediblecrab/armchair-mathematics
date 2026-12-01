{
  "action": "extremes",
  "reason": "The two-factor truncation tests leave a distinct regime open: three projective factors growing at different rates, with a rank cap on two factors before the final truncation. Exact leading terms can screen whole growth regimes for failure without enumerating large lattices.",
  "hypothesis": {
    "idea": "Test M(q) = Tr_r(Tr_s(PG(a−1,q^u) ⊕ PG(b−1,q^v)) ⊕ PG(c−1,q^w)) for q = 2^k. Use genuine caps max(a,b) < s < a+b and max(s,c) < r < s+c. The inner cap may change which factor contributes the dominant flags at adjacent gamma degrees.",
    "why": "Write d_j = deg_q([t^j]G). If 2d_j < d_{j−1}+d_{j+1}, then gamma coefficients violate log-concavity for all sufficiently large q, ruling out real-rootedness. Even when the degrees are concave, a rescaled limiting polynomial can have nonreal zeros.",
    "compute": "Start with a,b,c in {2,3,4,5} and u,v,w in {1,2,3}. Compute exact flag counts recursively: use Gaussian counts at the leaves, interleave rank profiles at direct sums, and at each truncation retain flats strictly below the cap and adjoin a new top. Perform flag inclusion–exclusion before taking leading terms. Test degree inequalities first, then use Sturm counts on leading-coefficient polynomials along upper hull edges, removing monomial factors. For any failure, double q from 2 until an explicit finite instance fails; verify its actual polynomial independently by characteristic-kernel inversion and an exact root count."
  }
}
