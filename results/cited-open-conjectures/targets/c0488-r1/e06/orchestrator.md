{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The linkage calculation can test every cubic case in P⁴ in one enumeration: the residual Hilbert vector determines both the point count and the dimension of the space of cubics through the points.",
  "hypothesis": {
    "idea": "Every realizable residual vector a in a (3,3,3,3) complete intersection satisfies Σaᵢ ≥ 81 − H′₍₁₊ₜ₎(3,4), where t = Σᵢ≥₅ aᵢ.",
    "why": "Linkage gives |Z| = 81 − Σaᵢ and dim I(Z)₃ = 35 − (31 − t) = 4 + t. Thus the proposed inequality is exactly the conjectured upper bound at the largest r supported by Z, not a proxy for it.",
    "compute": "Independently reproduce the seven rows and two split counts at length 35 and t ≥ 5 as a control. Then enumerate once across all lengths, retaining the minimum surviving length for each t. Inspect length 41 with t ≥ 6 first: it is necessary for a 40-point counterexample at r = 10, where the prediction is 39. Treat any surviving vector only as a target for geometric realization; a counterexample still requires explicit cubics, certified rank, and a certified finite zero set."
  }
}
