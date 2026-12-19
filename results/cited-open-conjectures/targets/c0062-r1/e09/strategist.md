[
  {
    "idea": "Reflect small, known-positive pairs in a rectangle chosen so that the integral-form normalization loses a positive factor. Start with λ=(4,4,1,1,1,1), μ=(3,2,2,2,1,1,1) in a 4-by-7 rectangle. The reflected pair is λᶜ=(4,3,3,3,3), μᶜ=(3,3,3,2,2,2,1), of size 16.",
    "why": "The evidence favors positivity, but positivity of the seed does not imply positivity of its reflection. Variable inversion followed by a determinant twist preserves the monic Macdonald-to-Hall–Littlewood coefficient in seven variables. Thus A(λᶜ,μᶜ;k)=A(λ,μ;k)F(λᶜ)/F(λ), where F is the diagonal product in the log. Here the ratio is exactly ∏_{h=3}^5 [k+h]_t[2k+h]_t / ([2]_t[3k+6]_t). Its largest denominator bracket does not cancel within the ratio.",
    "compute": "Use seeds λ=(a,a,1^r) for (a,r)=(4,4),(4,5),(5,3), and all dominated μ of length r+3. Reflect in width a and height r+3. Compute only the seed coefficients by Pieri at k=2,7,13,31, multiply by F(λᶜ), divide exactly by F(λ), and scan every degree of the quotient.",
    "progress_signal": "A negative quotient coefficient gives an explicit reflected tuple to verify by (4.2). If none occurs, the run establishes full-degree positivity for those reflected pairs despite the uncancelled denominator in the normalization ratio."
  },
  {
    "idea": "Test targets with two substantial rows and a long tail of ones: λ=(5^s,3^s,1^s), μ=(4,3,1^m), m=9s−7, starting at s=2,3. These targets are neither binary nor covered by the six-row scan.",
    "why": "The two exceptional rows introduce alternating corrections to the single-column evaluation. Width five makes the cancellation inexpensive to test: two horizontal strips remove at most ten boxes, while the exceptional rows require seven. Only three excess boxes can contribute.",
    "compute": "Set n=9s, q=t^k and p_j(E)=(-1)^(j−1)u^j/(1−t^j). Splitting the first two variables off (4.2) and applying (5.2) to the tail gives A=(t;t)_m/(1−t)^n times [z^4 w^3 u^m] of J_λ[E+z+w;q,t](1−w/z)/((1−tw/z)(1+u/z)(1+u/w)). Expand in w/z, u/z and u/w. Evaluate J by two single-variable branching steps; the terminal value is J_ν[E;q,t]=u^|ν|q^n(ν′) by Macdonald duality and principal specialization. Try k=3,11, then k=56 at s=2, where the spacing k exceeds deg([11]_t!).",
    "progress_signal": "Scan the complete normalized polynomial, retaining the tail factorial. A negative must survive that multiplication and agree with direct Pieri extraction at the same degree; a negative in the alternating correction alone is not evidence against the conjecture."
  },
  {
    "idea": "Look at the first collision of the two lowest possible q-layers for a three-box transfer. Take λ=(6^3,4^p,2^p), μ=(5^3,4^p,2^p,1^3), p=1,2,3, and test 4k≤d<5k rather than offsets from the upper edge.",
    "why": "Write B_i(t)=[q^i P_μ(t)]J_λ(q,t). Here B_0=B_1=B_2=0: in the Hall–Littlewood Gram calculation, the order-j part of f[X−qX] removes and replaces at most j boxes, and λ has three boxes outside μ. The next band is therefore an exact two-term competition, with no unknown higher layers or large-k approximation.",
    "compute": "At k=11,23,47 compute B_3 and B_4 modulo t^(2k) by monic triangular orthogonalization modulo q^5, then multiplication by the integral-form factor. Use ⟨f,g⟩_{q,t}=⟨f[X−qX],g⟩_t and [q^j]f[X−qX]=(-1)^j Σ_{ρ⊢j}s_{ρ′}s_ρ^⊥f, retaining only paths that can reach μ within four box replacements. Put C_i=B_i/(1−t)^|λ|. For each 0≤r<k the requested coefficient at d=4k+r is exactly [t^(k+r)]C_3+[t^r]C_4.",
    "progress_signal": "Record the least normalized sum and its degree for each pair and k. A negative sum, independently checked by Pieri, is a certificate. The same run also checks the entire preceding band d=3k+r, where the coefficient is just [t^r]C_3."
  }
]
