[
  {
    "idea": "Close the n=4,6 proof gaps with one inverse-majority Gram bound. It needs only 36 rational vertex evaluations and supersedes the proposed n=6 protocol searches.",
    "why": "Weighting by the inverse magnitude of the first n−1 signs keeps the axial score and transverse budget tied to the same decoder coordinates. The weight is always finite because n−1 is odd.",
    "compute": "Sort 1≥a₁≥⋯≥aₙ≥0 and put ℓ=Σaⱼ, W=Σaⱼ², v=aₙ, u=(1−q)/q, β=E|Σsⱼ|. Use w=1/|Σ_{j<n}sⱼ|. Then E[1/w]=β and E[wssᵀ]=blockdiag(dI−γ11ᵀ,d−γ). For n=4,6 respectively, take (d,γ,B,U)=(1,1/6,5/2,1/3) and (5/6,11/120,15/4,5/27). Weighted Cauchy gives F²≤β(P+uD)/(1+u), with P=dW−γ[(ℓ−v)²+v²] and D=d(n−W)−γ(1−v²). On ℓ≤n−1, P+uD is convex in a at u=0,U since d(1−U)≥(n−1)γ. Check vertices (1 repeated j, then zeros), 0≤j≤n−1, and (1 repeated j, then n−j copies of 1−1/(n−j)), 0≤j≤n−2. The maxima at u=0,U are (3/2,35/18) and (15/8,259/120), respectively. Both endpoint bounds pass, and affinity covers 0≤u≤U. For U≤u≤1, W≥B gives P,D≤β; W≤B gives F²≤[B+u(n−B)]/(1+u)≤β² by Jensen.",
    "progress_signal": "This certifies F≤β throughout ℓ≤n−1, not just on a grid. The logged endpoint shell covers ℓ>n−1, and deletion covers n=5,7. No physical channel or choice of POVMs can yield a strict crossing at these four sizes."
  },
  {
    "idea": "Replace the n=8 subdivision audit with four rational endpoint comparisons and the tie-shell estimate.",
    "why": "Two affine tangents suffice on the middle interval. This gives a short, reproducible certificate independent of the reported leaf counts.",
    "compute": "Here β=35/16, D=8−ℓ²/8 and u₀=8/β²−1. Jensen leaves only ℓ>β² and u<u₀. Take c=21/40≥(β+√8)/(2β²). Majorize cD by its affine tangent T at ℓ=5 on [9/2,6] and at ℓ=7 on [6,7]. For k=⌊ℓ⌋ and X=Σ_{j≤k}sⱼ+ℓ−k, the logged smoothing bound gives F√(1+u)≤E f_T(X)+u/(2c). Joint convexity makes E f_T(X) convex on each integer subinterval. At ℓ=(9/2,5,6,7), round T upward to (3,13/5,2,1), respectively. The exact expectations are (419/192,227/104,35/16,35/16), all ≤β. Thus F≤β through ℓ=7. For 0<h=8−ℓ≤1, use the logged tie-shell inequality with α=5/16, G=Σ(1−aⱼ)² and L=α/(2h)+(1−α)/(2(2−h)). Since G/h²≥1/8, 2hL≤1 and h(2−h)L≤1/2, interpolation gives (2h−G)L≤15/16. Hence F√(1+u)≤β+15u/16≤β√(1+u), the last inequality following from √(1+u₀)<4/3. At h=0 the sum is scalar.",
    "progress_signal": "This certifies n=8 and, by deletion, n=9. Together with the first certificate and the log’s even-n≥10 bounds, it gives min(S₁,S₂)≤S_C(n,2) for every n≥4. The qubit question is therefore resolved in the no-sharing direction, not by a counterexample; d≥3 is separate."
  }
]
