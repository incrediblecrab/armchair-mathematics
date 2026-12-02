{
  "action": "deepen",
  "reason": "The unbounded-k search leaves only eight degree gaps per shape after reciprocity. Each gap admits a finite exact test covering every remaining k, rather than a larger sample.",
  "hypothesis": {
    "idea": "For μ=(4,3,2) and each of the three tested λ, every remaining gap polynomial has nonnegative coefficients in the bivariate Newton basis.",
    "why": "Write k=22+x+y and d=mk+11+x with x,y≥0. This parametrizes each gap exactly. Since D=16k+1, reciprocity reduces the test to m=0,…,7. The numerator has q-degree at most 10, so precisely the t-layers j≤m can contribute throughout the gap.",
    "compute": "With bᵢⱼ=[qⁱtʲs_λ]J_μ, form Fₘ(x,y)=Σ_{j≤m,i} bᵢⱼ binom((m−j)(22+x+y)+11+x−i+8,8). Compute all mixed forward differences ΔₓᵃΔᵧᵇFₘ(0,0) for a+b≤8. Nonnegativity of these integers certifies Fₘ≥0 on the whole quadrant because its total degree is at most eight. A negative difference is not a counterexample: require an explicit x,y with Fₘ(x,y)<0, then verify the resulting (μ,λ,k,d) directly using (2.1) and (1.1)."
  }
}
