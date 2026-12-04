{
  "action": "deepen",
  "reason": "The tall-shape runs tested moments, which can miss a negative coefficient. Macdonald duality makes an exhaustive coefficient test possible in four variables, without bounding the length of the Schur target.",
  "hypothesis": {
    "idea": "Test every coefficient for μ=(4,3^r,2,1), r=3,4,5 and k=3,4, including every λ≤μ.",
    "why": "Comparing coefficients of s_λ(X) in the dual Cauchy identity gives [s_λ]P_μ(q,t)=[P_{μ'}(t,q)]s_{λ'}. Here μ'=(r+3,r+2,r+1,1), and every partition dominating μ' has at most four parts. Thus one triangular solve per (μ,k) covers all λ.",
    "compute": "On the dominance filter α≥μ', form T_{αβ}=[s_β]P_α(q^k,q) by four-variable branching and solve T v=e_{μ'}. For λ=α', multiply v_α by the product over cells c of [arm(c)+k(leg(c)+1)]_q. Use exact series through floor(D/2), where D=A+kB−|μ|; reciprocity covers the other half. Independently recompute any negative entry from (2.1) and (1.1), reporting (μ,λ,k,d) and its exact coefficient. If none is negative, record the six exhaustive checks as bounded evidence only."
  }
}
