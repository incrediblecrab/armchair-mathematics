{
  "action": "deepen",
  "reason": "The census stops at size 12, before the first five-corner source (5,4,3,2,1). The rectangle results favor positivity, but they do not test what happens when several unequal rows transfer boxes at once.",
  "hypothesis": {
    "idea": "Search staircase sources (5,4,3,2,1) and (6,5,4,3,2,1), plus all partitions obtained by adding one box to either. Test dominated targets μ with 3–6 rows and at least three columns at k=2,3,4.",
    "why": "Prioritize pairs whose prefix deficits Σ_{j≤i}(λ_j−μ_j) are positive for every i<ℓ(μ) and reach at least two. These transfers cross every row boundary without splitting at an equal partial sum; they test interactions absent from single-box moves. Check the full polynomial, not just its edges.",
    "compute": "For each λ and k, use finite-variable Macdonald branching to compute the needed monomial coefficients, reusing them across targets. In descending dominance order solve F_λ[m_τ]P_λ(t^k,t)=Σ_{τ≤ν≤λ}A(λ,ν;k)[m_τ]P_ν(0,t); the diagonal is 1. Scan every coefficient of each resulting A. For any negative entry, record (λ,μ,k,d) and independently recompute [t^d]A by (4.2) before treating it as a counterexample."
  }
}
