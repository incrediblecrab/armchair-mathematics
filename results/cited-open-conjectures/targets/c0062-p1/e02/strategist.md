[
  {
    "idea": "Test five-row targets for which transfers across all four row boundaries can interact. Take λ=(6,5,4,1), μ=(5,4,3,2,2) or (4,4,3,3,2), and k=2,3,5.",
    "why": "The prefix-sum differences λ−μ are (1,2,3,2) and (2,3,4,2). No zero separates the extraction into smaller blocks. This tests cancellation among ten possible transfers, versus three in the balanced three-row search.",
    "compute": "In five variables compute [z^μ]Δ_t(z)J_λ(z;t^k,t)/(1−t)^16 using §4.1 and horizontal-strip branching. In expanding Δ_t, the total transfer across cut i cannot exceed the corresponding prefix difference. This leaves at most 72 and 180 distinct source exponent vectors, respectively, whose branching coefficients need to be cached.",
    "progress_signal": "Obtain six complete coefficient polynomials. For any negative entry, record (λ,μ,k,d,[t^d]C) and reproduce it by triangular elimination against the Hall–Littlewood monomial coefficients of Theorem 2.3."
  },
  {
    "idea": "Fix the eight-row target μ=(3,3,3,2,2,2,1,1) and search several sources at once through the dual expansion of W_(8,6,3)(t).",
    "why": "This target has three columns and is outside the binary near-column search. Duality makes the same coefficients accessible in four variables despite the eight primal rows; it does not posit a separate inequality.",
    "compute": "For k=3,6,11, expand W_(8,6,3)(t)=P_(8,6,3)(t,0) in monic P_σ(t,t^k), targeting σ=(6,5,4,2), (7,4,3,3), (5,5,4,3). Use branching and triangular elimination only on the dominance intervals from each σ to (8,6,3). If a_σ is the resulting coefficient, Hall duality followed by ω gives exactly C(σ′,μ;k)=a_σ·∏_{s∈σ′}[k·arm(s)+leg(s)+1]_t.",
    "progress_signal": "Inspect the nine products after exact cancellation, not the signs of the rational functions a_σ. A negative coefficient gives a specific primal source σ′ and degree to verify by direct pairing with Q′_μ(t)."
  },
  {
    "idea": "Search just below the top degree where the first q-dependent correction enters. Take λ=(4,3,3,2,2), μ=(3,3,2,2,2,2), and k=11,17,31.",
    "why": "All three k lie beyond the paper's size-14 check. Relative to its q=0 value, the integral-form hook factor starts with 1−q(t+t²+2t³+t⁴). The two arm-one cells contributing at the same offset make k+3 a specific degree offset to inspect, without mistaking that negative intermediate term for a certificate.",
    "compute": "Put f_ν(z)=[s_ν]J_λ(z^k,z)/(1−z)^14. Simultaneous parameter inversion fixes monic Macdonald P, so [t^(14k+31−r)]C equals [z^r]Σ_{μ≤ν≤λ} f_ν(z) z^8 K_{νμ}(z⁻¹). Each z^8 K_{νμ}(z⁻¹) is polynomial. For k≤r<2k only the constant and linear q terms of J are needed: compute them by orthogonality modulo q², using ∏ᵢ(1−q^(ρᵢ))=1−m₁(ρ)q modulo q² in the power-sum scalar product.",
    "progress_signal": "This gives 59 exact coefficients in the first band affected by q. Verify any negative by direct six-variable branching at its particular k and degree. If all are nonnegative, the band is excluded for these three k; the existing evidence still favors positivity."
  }
]
