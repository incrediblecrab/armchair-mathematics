[
  {
    "idea": "Look just above the modal degree for unequal indices, where transferring one position from the shorter permutation to the longer one can deplete the right tail.",
    "why": "The transfer increases the total number of permutation pairs by the factor (n+1)/m, but the typical sum of LIS lengths, approximately 2√m+2√n, moves downward. The right shoulder is where these effects compete.",
    "compute": "Build all rows through size 45 by Robinson–Schensted: start with f(empty)=1, sum f over removable-corner predecessors, and add f(λ)² to P_{|λ|,λ₁}. For 18≤n≤44 and 2≤m<n, compute C(a,b,d)=Σ_i P_{a,i}P_{b,d-i} and compare A=C(m-1,n+1,d) with B=C(m,n,d) at every degree.",
    "progress_signal": "Report (m,n,d,A,B) if A<B. Otherwise record the smallest exact A/B above the mode of B, excluding the identically equal top coefficient; this identifies which index gap and degree to extend."
  },
  {
    "idea": "Test diagonal pairs m=n at even degrees d=2k, where the balanced split k+k can contribute a negative term.",
    "why": "There is exact evidence for this mechanism: at n=4, k=3 the balanced contribution is 1·61−9²=−20, although the full coefficient is +19. The question is whether the other splits ever fail to compensate.",
    "compute": "Scan 18≤n≤144 and 3≤k≤12. Compute the needed LIS counts through width 23 from Gessel's determinants. An efficient exact series recurrence in z=x² is F₀=1, F₁=Σ_j z^j/(j!)², F_{h+1}=(F_h(zF_h′)′−z(F_h′)²)/F_{h−1}. Starting through degree 170 leaves enough precision for P_{s,h}=(s!)²[z^s](F_h−F_{h−1}) through s=145. Compute the full convolution at every tested degree.",
    "progress_signal": "Separate the balanced contribution T=P_{n-1,k}P_{n+1,k}−P_{n,k}² from the remaining sum R. Where T<0, the exact ratio R/(−T) measures compensation: below 1 gives a certificate (n,n,2k,T+R); a negative T alone does not."
  },
  {
    "idea": "Search a fixed distance r below the maximum degree with one index bounded and the other arbitrarily large.",
    "why": "At degree m+n−r, only permutations whose LIS misses at most r positions contribute. The top coefficient cancels, and the next coefficient difference is exactly 2(n−m+1)>0. Starting at r=2 tests whether redistributing the missing positions can reverse the sign.",
    "compute": "For 2≤m≤32 and 2≤r≤14, put E_a(t)=P_{t,t-a}, zero outside the support. Compute D(n)=Σ_{a+b=r}(E_a(m−1)E_b(n+1)−E_a(m)E_b(n)) by summing squared hook-length dimensions over shapes (t−a,μ), μ a partition of a. Check m≤n<2r directly. For t≥2a every μ fits and its tableau dimension is polynomial in t of degree a by the hook formula. Thus D(n) has degree at most 2r for n≥max(m,2r); interpolate it exactly from 2r+1 consecutive values.",
    "progress_signal": "Use exact real-root isolation to test one integer in each nonempty constant-sign interval on the remaining ray. A negative value gives (m,n,m+n−r,D(n)); otherwise that entire (m,r) family is ruled out, with no cutoff on n."
  }
]
