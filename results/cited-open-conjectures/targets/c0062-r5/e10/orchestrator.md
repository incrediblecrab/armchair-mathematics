{
  "action": "deepen",
  "reason": "The evidence favors positivity. A two-variable Cauchy identity can test every two-row source against the same target at once, including interior degrees at finite k that the stable upper-edge calculation does not reach.",
  "hypothesis": {
    "idea": "Stress-test two-row sources against targets μ=(m,m−1,…,2,1^s), with m=5,6 and s=4,8. These targets combine many removable corners with a long tail, at sizes 18–28 beyond the exhaustive census.",
    "why": "Set Y=x+y, q=t^k, and F_μ(Y)=(q;q)_n Q_μ[Y/(1−q);t]/(1−t)^n, where n=|μ| and the substitution is plethystic. Comparing the Hall–Littlewood and Macdonald Cauchy identities gives exactly C_{λμ}=c′_λ [P_λ(Y;q,t)]F_μ/(q;q)_n, with c′_λ=∏_{cells}(1−q^{arm+1}t^{leg}). Only two-row or one-row λ survive, with no restriction on the length of μ.",
    "compute": "At k=2,5,9 compute F from F_empty=1 by splitting Y/(1−q)=Y+qY/(1−q). The resulting recurrence sums, over proper subpartitions ν of μ, q^{|ν|} F_ν Q_{μ/ν}(Y;t)/(1−t) times ∏_{i=|ν|+1}^{n−1}[ki]. Evaluate the two-variable skew Q by two horizontal strips, then extract the monic Macdonald coefficients by triangular elimination. Check exact division when restoring c′_λ/(q;q)_n. Match a size-≤16 control first; independently verify any negative coefficient by vertical Pieri at the explicit λ,μ,k,d."
  }
}
