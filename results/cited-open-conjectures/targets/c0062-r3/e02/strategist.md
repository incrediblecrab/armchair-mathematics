[
  {
    "idea": "Test whether a repeated middle row produces a negative interior coefficient at small k. Use (λ,μ)=((6,4,4,1),(5,4,3,2,1)) and ((7,5,5,2),(5,4,4,3,3)), each at k=2,3.",
    "why": "Both pairs have strict dominance gaps at every proper prefix before the fifth row. Several vertical-strip paths therefore contribute to the same coordinate, and recovering the Macdonald-to-Hall–Littlewood transition requires subtraction. The first pair is a cheap test: its dominance interval has at most 24 elements.",
    "compute": "Set M_{νσ}=[P_σ(t^k,t)]e_{ν′} and H_{νσ}=[P_σ(t)]e_{ν′}. Compute them by vertical-strip Pieri recursion, using Macdonald VI (6.24) for M and (6.5)–(6.6) for H. Restrict the final-degree indices to [μ,λ], solve the unitriangular system Mv=H_{*,μ}, and multiply v_λ by ∏_{s∈λ}[k arm(s)+leg(s)+1]_t. Arithmetic modulo t^161 tests every degree 0 through 160 exactly.",
    "progress_signal": "For a negative at d, retain the signed integer and independently recover it from the five-variable extraction (4.2) applied to normalized J. If there is no hit, report the tested degree window without assuming that the observed endpoint U is a bound."
  },
  {
    "idea": "Search the 25 coefficients at degrees U−h, 0≤h≤24, simultaneously for all sufficiently large k and all dominance pairs of sizes 10–12.",
    "why": "This tests the opposite end from the first nonzero q-layer. For B_λ(t)=J_λ(t^k,t)/(1−t)^|λ|, simultaneous Macdonald parameter inversion gives B_λ(t⁻¹)=t^(−k n(λ′)−n(λ))B_λ(t). Thus a high-degree sign can be tested using low-degree Hall–Littlewood data, without assuming U is the endpoint.",
    "compute": "Cache b(t⁻¹,t)=K(t)⁻¹K(t⁻¹) and put L_λ=∏_i(t;t)_{m_i(λ)}. Expand G=t^(n(μ)−n(λ)) L_λ b_{λμ}(t⁻¹,t)/(1−t)^|λ| through degree 24. For k≥n(λ)+25, [t^h]G is exactly the h-th coefficient of the reversed coordinate t^U⟨B_λ(t⁻¹),Q′_μ(t⁻¹)⟩: replacing B_λ(t) by L_λ P_λ(t)/(1−t)^|λ| costs O(t^k), and t^n(μ) Q′_μ(t⁻¹) is polynomial.",
    "progress_signal": "A negative at h gives the explicit choice k=n(λ)+25 and d=k n(λ′)+n(μ)−h; verify the signed coefficient by direct normalized-J extraction at that k. A clean scan excludes this entire band for every k above the threshold, not just for sampled values."
  },
  {
    "idea": "Use the dual transition to test tall four-column sources against three-column targets. Take η=(m+2,m,m−2), ρ=(m,m−1,m−3,4), and (λ,μ)=(ρ′,η′), for m=7,8,10 and k=2,5.",
    "why": "These targets have at least five rows of length three, unlike the logged near-column targets. Transposition makes the calculation small: the three prefix gaps between η and ρ are 2,3,4, so [ρ,η] contains at most 60 partitions regardless of m.",
    "compute": "Compute W_η(t)=P_η(t,0) by q-Whittaker branching in four variables. On [ρ,η], use monomial triangular subtraction to obtain r=[P_ρ(t,t^k)]W_η(t). Hall-dual bases and Macdonald duality give the original conjecture's coordinate as r·∏_{s∈ρ′}[k arm(s)+leg(s)+1]_t. Cancel exactly before inspecting signs; the rational coordinate r alone is not the test.",
    "progress_signal": "At m=7 the primal pair is already ((4,4,4,4,2,2,1),(3,3,3,3,3,2,2,1,1)). For any negative, retain r, the hook product, k, d and the signed integer, then verify it by primal Pieri extraction. This tests the dual direction without treating it as a different conjecture."
  }
]
