[
  {
    "idea": "Delete both endpoints of a diagonally clipped rectangle. Take R = {(i,j): 1≤i≤r, s+1≤j≤b, i≤j} and remove (1,s+1) and (r,b). A first test is (r,s,b)=(8,3,11), giving λ/μ=(11,10,9,8,7,6,5,3)/(4,2,1).",
    "why": "The deleted cells are the unique minimum and maximum. Every filling of the remaining shape by 1,…,t extends uniquely when those endpoints are fixed to 1 and t. Thus, if G counts fillings of R, inclusion-exclusion gives F(t)=G(t)−2G(t−1)+G(t−2). This tests whether a second difference destroys positivity, rather than whether extending a row makes a positive coefficient small.",
    "compute": "Sweep r=8,…,10, s=2,3,4 and b=r+2,…,r+4. Compute G at 0,…,|R| by iterating the ideal-lattice zeta transform, then interpolate exactly. Even the largest ambient staircase has only 2^14 ideals. Test H=G′(0)−2G′(−1)+G′(−2).",
    "progress_signal": "The sign changes exactly when 2G′(−1)−G′(−2)>G′(0). For a hit in any of the three searches, retain λ, μ and independently recompute the strict-chain counts C₁,…,C_d on that interval. With D=lcm(1,…,d), the negative integer Σₖ(−1)^(k−1)(D/k)Cₖ is the certificate."
  },
  {
    "idea": "Join an r-by-w rectangle to a shifted straight shape ν by one vertical edge. Put b=ν₁, λ=(b+w+r−1,…,b+w,ν₁,ν₂,…) and μ=(b+r−1,…,b). Test both (r,w) and (w,r).",
    "why": "Without the edge, the filling polynomial factors and its linear coefficient is exactly zero. The only new constraint is x≤y, where x is the rectangle’s southwest entry and y is the shifted piece’s northeast entry. Swapping r and w preserves the rectangle’s polynomial but reflects the distribution of x by v↦t+1−v. This isolates the effect of the attachment from the effect of size.",
    "compute": "Use r=3,…,5, w=5,…,7 and ν in {(5,4,2,1),(6,4,3,1),(6,5,3,2)}. For each marked component P let M_P(t,v) count fillings with marked entry ≤v. Compute it as Σ_I F_I(v)F_{P−I}(t−v) over ideals I containing the mark, by splitting at threshold v. Then F(t)=Σᵥ M_rect(t,v)[M_ν(t,v)−M_ν(t,v−1)]. Evaluate through the cell count and take exact forward differences; the rectangle needs at most binom(12,5)=792 ideals.",
    "progress_signal": "Record the exact pair (H(r,w),H(w,r)) at each fixed ν. A negative member identifies a specific orientation to certify; a large difference between two positive members measures attachment sensitivity but is not a counterexample."
  },
  {
    "idea": "Test whether the relative positions of notches on two boundaries can change the sign. Start with A≤i+j≤B=A+h−1 in the shifted grid i≤j, i,j≥1. On rank A remove cells with row i≡0 mod 3; on rank B remove cells with row i≡p mod 3. Spare the first and last cell of each boundary rank.",
    "why": "The notches change which minima and maxima lie above one another without changing the height h. No two adjacent boundary cells are removed, so every remaining cell still lies on a chain of h cells. Varying p tests the interaction of two irregular boundaries, which a sweep with a fixed inner staircase does not isolate.",
    "compute": "Use A=12,14, h=5,6 and p=0,1,2, with each unnotched band as a control. Before notching, λᵢ=max(0,B−2i+1) and μᵢ=max(0,A−2i); add one to μᵢ at each lower-rank notch and subtract one from λᵢ at each upper-rank notch. For d remaining cells write F(t)=t(t+1)⋯(t+h−1)Q(t). Purity and order-polynomial reciprocity give Q(−t−h+1)=(−1)^(d−h)Q(t), so only floor((d−h)/2)+1 positive integer filling counts are needed to interpolate Q exactly.",
    "progress_signal": "Compare Q(0) across phases at fixed A,h. Its sign is decisive because H=(h−1)!Q(0). If every phase stays positive, report the exact minima as finite evidence favoring the conjecture, consistent with the log, not as a proof."
  }
]
