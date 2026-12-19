[
  {
    "idea": "Test the first non-hook shapes obtained by adding one box to a hook: μ=(r,2,1^(s−1)) for (r,s)=(8,6),(10,7),(12,8), with k=3,4,5 and every λ dominated by μ.",
    "why": "Multiplying P_(r,1^s) by e₁ gives exactly three Pieri terms. Isolating μ subtracts two hooks. The most interesting λ are those where both subtracted hooks contribute to the same Schur coordinate; negativity in either intermediate subtraction alone is not enough.",
    "compute": "Compute the hooks by (4.6), starting from the normalized row coefficient [m]_q! s_λ(1,q,…,q^(k−1)) from Lemma 3.6. Convert to P using (1.1), isolate P_μ by the one-box Macdonald Pieri rule, then multiply by ∏_{c∈μ}[arm(c)+k(leg(c)+1)]_q. This gives the full normalized Schur polynomials by exact univariate arithmetic.",
    "progress_signal": "Record the first (μ,λ,k,d) with a negative integer after all divisions, and independently reproduce that coefficient from (1.1) and (2.1). If none is negative, the scan excludes every degree and output shape for these nine inputs."
  },
  {
    "idea": "Look for a drop between adjacent central weights. Take k=3, μ′=(a,4,3,2,1) for a=6,8,10, and λ=(2^r,1^(n−2r)) for n/2−2 ≤ r ≤ n/2.",
    "why": "Macdonald conjugation turns these two-column Schur targets into two-row targets. At each q-degree the desired coefficient is the difference of two adjacent weight multiplicities, so even positive monomial coefficients can expose a counterexample through a single drop toward the center.",
    "compute": "By Macdonald duality, evaluate F(y)=J_{μ′}(1,q,q²,y,yq,yq²; q³,q)/(1−q)^n. Use finite-variable Macdonald branching, caching inner partitions; the first three variables admit principal specialization. Since λ′=(n−r,r), the exact requested coefficient is [q^d y^r](1−y)F(y). All three targets come from one evaluation per μ.",
    "progress_signal": "Find [q^d y^(r−1)]F > [q^d y^r]F. Report both integers: their difference in the opposite order is the negative Schur coefficient. Equality is a zero, not a counterexample."
  },
  {
    "idea": "Search the first degree window where t can change the answer: k ≤ d < 2k. Use μ=(5,5,2,2),(6,5,2,2),(6,5,3,2), every dominated λ, and 2 ≤ k ≤ 16.",
    "why": "Only the t⁰ and t¹ terms of J_μ can contribute in this window. A promising λ is one where the t=0 Schur coefficient starts late in q, leaving little to offset the first signed correction. No bivariate interpolation or estimate of higher terms is needed.",
    "compute": "Put W_ν=P_ν(q,0) and D=p₁∂/∂p₁. Differentiating (2.1) and (1.1) gives J_μ=W_μ−tV_μ modulo t², where V_μ=(Σ_{leg(c)=0}q^arm(c))W_μ + Σ_{ν<μ}([W_ν]D W_μ)W_ν. Only ν sharing a one-box predecessor with μ enter the second sum. Use [s_λ]W_ν=K_{λ′,ν′}(q) and truncate all series after q³¹.",
    "progress_signal": "For d=k+j, 0 ≤ j < k, compare the exact integers A=[q^(k+j)s_λ]W_μ/(1−q)^n and B=[q^j s_λ]V_μ/(1−q)^n. B>A certifies the actual coefficient A−B<0; otherwise the entire tested window is excluded, not just its leading degree."
  }
]
