{
  "action": "deepen",
  "reason": "The evidence favors positivity. The next five unproved layers admit a terminating exact search over all column gaps, so they can be settled rather than sampled.",
  "hypothesis": {
    "idea": "Every coefficient split is nonnegative for all gaps at (r,d)=(3,11),(4,13),(5,16),(6,20),(7,26). Test this with translated gap-Newton certificates.",
    "why": "Writing m=2(d−D), the leading form c(Σj_v²)^(m/2) contains every degree-m gap monomial with positive coefficient: the linear part of j_r is the sum of all gaps. Thus every mixed forward difference of order ≤m has a strictly positive leading form on the nonnegative unit simplex. All these differences are positive once the total gap is sufficiently large, without needing an explicit cutoff.",
    "compute": "For each layer and p≤d/2, compute the exact table A_α(g)=Δ^αF_p(g) at g=0 for |α|≤m. At each visited g, test A_0(g) first: if negative, report I₀,J and verify [x^(ΣI₀+ΣJ−d)a^(d−p)b^p] directly from (8.1). If the entire table is nonnegative, Newton expansion certifies the whole orthant above g. Otherwise visit each uncovered child g+e_i, using A_α(g+e_i)=A_α(g)+A_{α+e_i}(g), with orders above m zero. Deduplicate nodes. A negative higher difference triggers subdivision, not a counterexample."
  }
}
