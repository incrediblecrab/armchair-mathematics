[
  {
    "idea": "Test deletion of the first one or two cells from a long shifted straight shape. Take μ=(1) or (2) and λ=(a,b,c,d) with 28≥a>b>c>d≥1; start with λ=(24,15,7,2).",
    "why": "Write Fλ(t)=|ShPPλ(t−1)| and ∇F(t)=F(t)−F(t−1). Fixing the unique minimum cell to 0 gives the first backward difference. After deleting (1,1), the cell (1,2) is again the unique minimum, so the two target polynomials are exactly ∇Fλ and ∇²Fλ. The straight-shape theorem does not settle their signs: even ∇ applied to t²(t+1) gives 3t²−t.",
    "compute": "Compute Fλ(t) for all outer shapes simultaneously by counting t-step weak inclusion chains from ∅ to λ through strict subpartitions. For r=1,2 set m=|λ|−r. Evaluate ∇ʳFλ at t=2,…,m+2 and use exact interpolation weights, shared by degree, to screen the linear coefficient first.",
    "progress_signal": "For r=1, the precise sign-crossing condition is Fλ′(−1)>Fλ′(0). For either deletion, retain the first negative rational coefficient together with λ, r and the m+1 integer counts that certify it."
  },
  {
    "idea": "Join a p-by-q rectangle to a shifted staircase of r rows by just one vertical comparison. Test 2≤p,q≤5 and 3≤r≤9. With C=p+r, set λᵢ=C+q−i and μᵢ=C−i for 1≤i≤p; set λᵢ=C+1−i and μᵢ=0 for p<i≤C.",
    "why": "The two pieces separately have nonnegative counting polynomials. The only constraint coupling them is a≤b, where a and b are the entries at (p,C) and (p+1,C). Thus a negative coefficient would isolate the effect of this single inequality rather than the complexity of either piece.",
    "compute": "Use labels 1,…,t. Compute pinned counts A_t(u) and B_t(v) for a=u and b=v separately. For either piece P with marked cell x, the count with x≤s is the sum over order ideals I containing x of Ω_I(s)Ω_{P\\I}(t−s), where Ω counts weak fillings; difference in s to pin x. The joined count is Σ_v B_t(v)Σ_{u≤v}A_t(u). Interpolate exactly at t=0,…,pq+r(r+1)/2.",
    "progress_signal": "Record the first (p,q,r), monomial degree and negative rational coefficient. If none occurs, full interpolation rules out this entire parameter box, not merely a negative linear term."
  },
  {
    "idea": "Search compact connected shapes with at least three minimal cells and three maximal cells, starting inside Δ₉=(9,8,…,1). These have several competing inner and outer corners; (9,7,5,3,1)/(6,4,2) is a seed.",
    "why": "A simultaneous interval calculation makes the search conclusive at a fixed staircase size. Let Z_{μλ}=1 if μ⊆λ and 0 otherwise. Then (Zᵗ)_{μλ} counts exactly the requested fillings via their level ideals. Consequently L=log Z gives every linear coefficient, and [tᵏ]Zᵗ=Lᵏ/k!. A negative higher coefficient anywhere therefore forces a negative linear coefficient on some subinterval.",
    "compute": "Index Z by the 512 strict subpartitions of Δ₉. Set A=Z−I and compute rows of L=Σ_{j=1}^{45}(−1)^{j−1}Aʲ/j using integer strict-chain counts and the common denominator lcm(1,…,45). Apply Z by subset sums over subpartitions rather than dense matrix multiplication. Rank the many-corner shapes first, but keep all intervals in the calculation.",
    "progress_signal": "For a negative entry, output μ, λ and the strict-chain counts (Aʲ)_{μλ}; their alternating sum divided termwise by j is an exact certificate. If every entry is nonnegative, the matrix-power identity proves all coefficients nonnegative for every shape inside Δ₉."
  }
]
