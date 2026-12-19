{
  "action": "deepen",
  "reason": "Two cells inside saturation is the first regime not covered by the existing branching certificates. It introduces two successive subtractions, yet the exact calculation needs only partitions of tail size. This is a better counterexample search than testing more rectangle lifts, whose factors preserve positivity.",
  "hypothesis": {
    "idea": "Test μ=(km−2,τ), λ=(m^k,σ) with |τ|=|σ|+2, starting with k=3, μ=(10,3,2), λ=(4,4,4,2,1).",
    "why": "In sλ[(1+q+⋯+q^(k−1))(X+y)], the highest y-degree is km, while μ first contributes at degree km−2. Extracting those top three degrees isolates the desired coefficient without solving the full degree-|μ| Gram system.",
    "compute": "Use Macdonald branching to recover the P-basis coefficients in descending first-part order km, km−1, km−2, subtracting all previously recovered contributions at each step. Multiply the coefficient for μ by Eμ, as required by the Cauchy identity, and inspect its exact q-coefficients through D/2. After the seed, scan k=2,3,4, 2≤m≤6 and |τ|≤7 over valid partition pairs. Verify any negative entry independently from (1.1) and (2.1), reporting (μ,λ,k,d) and the exact coefficient."
  }
}
