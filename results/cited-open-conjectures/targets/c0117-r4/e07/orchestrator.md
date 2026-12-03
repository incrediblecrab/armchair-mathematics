{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. A branching bound appears to exclude the entire region t≥3m−4 for every n≥m. Unlike extending a cutoff, this would force any counterexample at large degree to have a proportionally large shorter index m.",
  "hypothesis": {
    "idea": "Prove the two-sided growth bounds j h_j(n)+h_{j−1}(n) ≤ h_j(n+1) and h_i(m) ≤ (2m−3)h_i(m−1)+h_{i−1}(m−1) for m≥2. In the convolution the shifted terms cancel, leaving D ≥ Σ_{i+j=t}(j−2m+3)h_i(m−1)h_j(n). Every supported term is nonnegative when t≥3m−4.",
    "why": "For the lower bound, inserting the maximum in any of the first j slots preserves LIS j; appending it to an LIS-(j−1) permutation gives a disjoint contribution. For the upper bound, write f^λ=a+b for each width-i shape of size m, where a counts tableaux whose largest entry is in the first row and b counts the rest. Then Σa²=h_{i−1}(m−1). Upward Young branching gives Σf^λ b≤(m−1)h_i(m−1): for each predecessor ν of width i, the excluded first-row extension alone has dimension at least f^ν. Adding a new bottom row to each ν gives Σb²≥h_i(m−1). Now use (f^λ)²−a²=2f^λ b−b².",
    "compute": "Verify the identities at the support boundaries and check the bounds against exact RSK rows. Then retain the exact upper difference h_i(m)−h_{i−1}(m−1) instead of its bound and test the resulting individual split inequalities just below t=3m−4. If a split fails, it only marks the limit of the method; report a counterexample only if the full exact convolution has A<B."
  }
}
