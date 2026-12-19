{
  "action": "deepen",
  "reason": "The two-cell scan found no failure, but it does not cover the third branch subtraction. Test that subtraction across a family rather than drawing a conclusion from one small example.",
  "hypothesis": {
    "idea": "A negative coefficient may first appear three cells inside saturation: μ=(km−3,τ), λ=(m^k,σ), with |τ|=|σ|+3. Start with k=3, μ=(9,3,2), λ=(4,4,4,2).",
    "why": "Only four y-degrees are needed. At degree km−j, the skew-Schur expansion uses diagrams obtained by deleting j cells from (m^k), so the new case j=3 remains small enough for exact computation.",
    "compute": "Set A=1+q+⋯+q^(k−1). In sλ[A(X+y)], descend from y-degree km to km−3. At each degree a, subtract the Macdonald branches with first part greater than a, then expand the residual in Pη(X) to recover F_{(a,η),λ}/E_{(a,η)}. Multiply by Eμ and check every coefficient exactly. After the seed, scan k=2,3,4, 2≤m≤6 and |σ|≤4 over valid pairs with λ dominated by μ. For any negative coefficient, report (μ,λ,k,d) and independently recompute [q^d]F from (2.1)."
  }
}
