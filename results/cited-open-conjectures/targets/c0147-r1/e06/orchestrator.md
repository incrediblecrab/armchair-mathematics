{
  "action": "deepen",
  "reason": "The cubic band is the first place where changing a column-height gap from 2 to 3 alters the cell product. This gives a controlled test of a new negative contribution without treating the four cancellation zeros as counterexamples.",
  "hypothesis": {
    "idea": "Test whether the negative cubic hook contribution survives specialization for μ=(3^r,2^s,1^h), with r=2,3,4 and s,h=2,3.",
    "why": "Modulo t⁴, the cell product is 1−3t+(8−𝟙_{r≥3}−q^{𝟙_{s=2}}−q^{𝟙_{h=2}})t³. A gap of 2 places an arm-one cell at leg two, contributing −qt³; a gap of 3 replaces it by −t³. The lower hook layers agree across all these cases.",
    "compute": "Solve (2.1) modulo (q⁴⁸,t⁴) for every dominated λ; the cubic term of the inverse norm-denominator product is binom(m₁+2,3)+m₁m₂+m₃. After multiplying by the cell product and dividing by (1−q)^|μ|, call the four layers A,B,E,F. For 2≤k≤12 and 3k≤d<4k, test the exact total A_d+B_{d−k}+E_{d−2k}+F_{d−3k}. Verify any negative total by specializing t=q^k before Gram–Schmidt and report (μ,λ,k,d) and its integer coefficient."
  }
}
