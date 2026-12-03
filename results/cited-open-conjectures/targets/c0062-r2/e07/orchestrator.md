{
  "action": "deepen",
  "reason": "Use the dual arrow to test entire families beyond size 14 without building another full transition matrix. For a rectangular source, the dual coefficient is a constant term in just three or four variables, regardless of the rectangle’s height.",
  "hypothesis": {
    "idea": "Test λ=(r^m) for r=3,4 against every target μ with μ₁<r. These pairs have strict dominance excess at every proper prefix; targets with μ₁=r already reduce by deleting a common first row.",
    "why": "Macdonald duality gives [P_μ(t)]P_λ(t^k,t)=[P_{λ′}(t,t^k)]W_{μ′}(t). In r variables, P_{λ′}=(x₁⋯xᵣ)^m. Finite-variable Macdonald orthogonality therefore gives C_{λμ}(k)=hₖ(λ)·CT[(x₁⋯xᵣ)^(−m) W_{μ′}(x;t) Δ]/CT[Δ], where Δ=∏_{i≠j}∏_{a=0}^{k−1}(1−t^a xᵢ/xⱼ). The signed kernel makes this a genuine cancellation test, and it is independent of m.",
    "compute": "First match the constant-term formula to certified rectangular entries through size 14. Then scan 15≤rm≤48, k=2,3,4,6, and every partition μ′ of rm with at most r−1 parts. Compute only the monomial coefficients of W_{μ′} selected by the shifted support of Δ, using q-Whittaker branching. Multiply by hₖ(λ), divide exactly by CT[Δ], and inspect the quotient. Verify any negative coefficient by an independent conversion and report (λ,μ,k,d,[t^d]C); a negative coefficient before division is not a counterexample."
  }
}
