[
  {
    "idea": "Remove the two forced smallest cells. Test μ=(2) and λ=(L,a,b,c) with 10≤L≤50 and 2≤c<b<a≤8.",
    "why": "Let Fλ(t) count straight-shape fillings with t possible values. The cell (1,1) is the unique minimum, and after deleting it, (1,2) is the unique minimum. Summing over each minimum's value gives the exact skew count Fλ(t)−2Fλ(t−1)+Fλ(t−2). The straight-shape theorem proves positivity of Fλ, but taking two backward differences need not preserve it.",
    "compute": "Tabulate all Fν(q) inside (50,8,7,6) together: initialize F∅(0)=1 and all other entries at zero, then use Fν(q+1)=Σρ⊆ν Fρ(q) over strict partitions. Interpolate each Fλ through degree |λ| over the rationals, take the indicated differences, and inspect every monomial coefficient.",
    "progress_signal": "The linear coefficient is negative exactly when 2Fλ′(−1)>Fλ′(0)+Fλ′(−2). Record λ and the exact signed difference, or the degree and rational value of any negative higher coefficient."
  },
  {
    "idea": "Attach a long chain to a shifted triangle by one inequality: λ=(r+w,r,r−1,…,1), μ=(r), with 3≤r≤8 and 2≤w≤60.",
    "why": "The top row is a w-cell chain. Its only contact with the lower triangle is in column r+1, where its first entry must not exceed the entry at y=(2,r+1). Without that inequality the count is a product divisible by t². Thus the sign of the linear coefficient comes entirely from the fillings excluded by this one comparison.",
    "compute": "Use values 1,…,q. Tabulate A_r(q,s), the number of triangle fillings with y=s, by order-ideal DP, splitting at the ideal of cells with value ≤s and differencing the cumulative counts. Reuse this table for every w. The excluded count is E_w(q)=Σ_s A_r(q,s) binom(q−s+w−1,w): every top-row entry must exceed s. Interpolate E_w exactly at q=0,…,w+r(r+1)/2.",
    "progress_signal": "A positive [t]E_w(t) certifies the negative coefficient −[t]E_w(t) for the stated λ/μ. The parameters, integer values of E_w, and this rational coefficient form a reproducible certificate."
  },
  {
    "idea": "Test thick shapes with several interlocking corners: take μ=(2s−1,2s−3,…,1), s=3,4,5, and λ₁≤13. Prioritize shapes with at least three surviving diagonal cells, three distinct right row endpoints, and overlaps of at least two columns between consecutive rows.",
    "why": "These shapes have neither a small notch nor a single-column join. Their linear coefficient measures cancellation between odd- and even-length chains of intermediate strict partitions. One computation per inner boundary can test every outer boundary for that cancellation.",
    "compute": "On strict partitions with largest part ≤N, set Z[α,β]=1 if α⊆β and 0 otherwise. Threshold ideals of a filling give |ShPPλ/μ(q−1)|=(Z^q)[μ,λ]. Hence [t] is the corresponding entry of log Z. Starting at μ, compute C_k=((Z−I)^k)[μ,λ] by repeated strict-inclusion sums; stop at m=|λ|−|μ|. Run all sources for N=9, then just the three specified sources for N=13.",
    "progress_signal": "A negative Σ_{k=1}^m (−1)^(k−1)C_k/k certifies a counterexample; retain μ, λ and the integer C_k vector. Conversely, if the entire N=9 logarithm is entrywise nonnegative, exp(t log Z) certifies every coefficient for every shape in that range, not just the linear ones."
  }
]
