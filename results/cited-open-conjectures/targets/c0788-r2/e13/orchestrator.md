{
  "action": "extremes",
  "reason": "At n=18 the selected direction must have at least nine occupied heights, but the densest supports have not been tested. One guaranteed point at each occupied height gives an exact lower bound on the direction score before row sizes are enumerated. A positive bound excludes that support and all its supersets as selected directions.",
  "hypothesis": {
    "idea": "Test whether dense height supports force S(y)>0 regardless of how the remaining points are placed. Pair each subset of the remaining points with its complement to strengthen the bound.",
    "why": "The two complementary subsets have height sums t and σ−t, where σ is the total residual height. Bounding their joint contribution preserves a constraint lost by minimizing the two contributions separately. The test uses only integer arithmetic and retains score-zero cases.",
    "compute": "At n=18 enumerate affine support orbits from 18 occupied heights down to nine. Let B contain one labelled point at each guaranteed height, r=37−|B|, and w(s)=108[18|s]−36[9|s]−24[6|s]+8[3|s]−3[2|s]+1. By subset DP compute f_k(t)=Σ_{D⊆B, |D|=18−k}w(t+ΣD), using height sums and zero for impossible sizes. For each feasible residual total σ modulo 18 compute L(σ)=Σ_{k=0}^r binom(r,k) min_t(f_k(t)+f_{r−k}(σ−t)), taking t=0 for k=0 and t=σ for k=r. Complement pairing gives 2S(y)≥L(σ); prune only if every feasible σ gives L(σ)>0. On surviving supports, branch on row sizes 5–7 as the maximum, add guaranteed copies to B, and repeat before the row-mask and mod-3 tests. Report the largest surviving support size; certify any proposed counterexample from its full coordinates by independently computing N(A)=0."
  }
}
