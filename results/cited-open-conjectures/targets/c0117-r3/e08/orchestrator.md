{
  "action": "deepen",
  "reason": "The conjecture is supported, not settled. The exclusion of all m≤106 still depends on an unverified low-column claim. An exact finite certificate can settle that claim without searching every n below the large-gap cutoff.",
  "hypothesis": {
    "idea": "Certify TP2 and both monotonicities of L through column 20 for every size, using one moment anchor per column and a finite bridge.",
    "why": "Write R(s,k)=A(s+1,k)/A(s,k). Eventual log-convexity of A(s,k) makes R(s,k) nondecreasing and, since A(s,k)≤k^(2s), bounded above by k². For s≥3693 and 2≤k≤20, branching gives L(s,k)>(k−1)². Thus L(s,k)>R(s,k−1), proving width monotonicity and TP2 on the common tail. TP2 makes A(s,k−1)/A(s,k) nonincreasing, so L(s,k)=R(s,k)−A(s,k−1)/A(s,k) is also nondecreasing in s.",
    "compute": "Generate exact Gessel counts for k≤20. For each k=2,…,20 set F=F_k, G=F_{k−1}, J_s=F(s)F(s+2)−F(s+1)². Find and report an anchor u with J_u>(k⁴+(k−1)⁴)F(u)G(u) and J_{u+1}>k²(k−1)²J_u. Log-convexity of J and the moment support bounds propagate these inequalities, proving log-convexity of F−G from u onward. Up to B=max(3693, all anchors), check the three adjacent inequalities directly by integer cross-products on their supports, including boundary equalities. Publish reproducible code and anchors. If a comparison fails, test the affected full convolution coefficients independently; only a negative full coefficient is a counterexample."
  }
}
