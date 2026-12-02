{
  "action": "deepen",
  "reason": "Test the entire upper-tail cone m≥2t+1, where t=m+n−d is the deficit. A stable recurrence could settle every t in this cone at once, rather than extending the verified cutoff t≤16 one degree at a time.",
  "hypothesis": {
    "idea": "Put R_s(y)=y^s P_s(1/y). For s≥2t, R_s should agree through degree t with F_s=(1−y)^(−1) Σ_j binom(s,j)^2 j! y^j(1−y)^(2s−2j). Prove this from RSK and Jacobi–Trudi: the dimensions of shapes (s−r,μ), |μ|=r≤t, are the Schur coefficients in degree r of (1+p₁)^s Σ_i(−1)^i e_i. Taking squared Hall norms in the power-sum basis gives the proposed formula.",
    "why": "The Laguerre recurrence gives F_{s+1}=(1+(2s−1)y+y²)F_s−s²y²F_{s−1}. Thus E_{m,n}=F_{m−1}F_{n+1}−F_mF_n equals (n−m+1)y F_{m−1}(2F_n−(n+m−1)yF_{n−1})+(m−1)²y²E_{m−1,n−1}. The last term reduces the target deficit by two and stays inside the cone.",
    "compute": "Verify the stable formula against exact RSK rows, then certify the bracket through degree t−1. For 1≤r≤t−1 put k=n−r. Compare shapes (k,ν) and (k,μ) by growing the lower partition from size r−1 to r under Plancherel growth. In the hook formula the first-row correction changes by a factor at most (k−r+2)/(k−r+1), giving P_{n,k}/P_{n−1,k} ≥ (n²/r)((k−r+1)/(k−r+2))². Since n≥2r+2, this exceeds n, enough for bracket positivity. Check degree zero separately and close the induction. A failed intermediate bound is not a counterexample; only a negative original coefficient counts."
  }
}
