[
  {
    "idea": "Test four overlapping rows where one diagonal cell turns an ordinary skew filling count into a weighted count. Take λ=(n+7,n+4+a,n+1+b,n−2), μ=(s,r), with n∈{16,24,32}, a,b∈{0,1,2}, r∈{2,⌊n/3⌋}, and s∈{r+2,n−2}.",
    "why": "Deleting x=(3,3) leaves an ordinary skew shape Q with row starts (s+1,r+2,4,4). The only cover of x is y=(3,4), so a filling f of Q with labels 1,…,t has exactly f(y) extensions. Ordinary skew positivity controls the unweighted count, not this first moment. Even at s=n−2, all four rows share three columns.",
    "compute": "For k=1,…,t, count fillings of Q with f(y)≥k. This is exactly a lower bound k on both bottom rows, so each count is a 4×4 flagged skew-tableau determinant after adding i−1 to row i. Sum over k and interpolate at t=0,…,|λ/μ|, one batch per n.",
    "progress_signal": "Record the exact correction [t](Ω_{λ/μ}−Ω_Q). A negative correction locates the effect of the diagonal cell; it is a counterexample only if it is less than −[t]Ω_Q. Verify any crossing by proper-chain counts on the original four rows."
  },
  {
    "idea": "Test whether the negative slope of a maximum above four incomparable minima survives the intervening cells forced by shifted-diagram legality. Take λ=(c,c−1,…,c−r+1), μ=(c−2,c−3,c−a−3,c−a−4,c−b−5,c−b−6), with c∈{15,16,17}, r∈{8,9}, a∈{3,4}, b∈{6,7}.",
    "why": "These shapes have exactly four minima, in rows 1,3,5,7, and one maximum M=(r,c). The bare four-minimum star has slope [t]Σ_{k=1}^t k⁴=−1/30. It is only a control: the proposed shapes retain every required comparison, and a,b vary how soon the four branches meet.",
    "compute": "For each of the 24 shapes, remove M and compute its order polynomial G(t)=Σ_j g_j t^j by ideal DP. Conditioning on the label of M gives Ω(t)=Σ_{k=1}^t G(k), hence [t]Ω=Σ_j g_j B_j(1), with B₁(1)=1/2 and B₄(1)=−1/30.",
    "progress_signal": "Compare the absolute total of the negative Bernoulli contributions with the positive total as a,b vary. If the former exceeds the latter, save λ, μ and the full proper-chain vector of the intact shape to certify the sign independently."
  },
  {
    "idea": "Search for a failure of positivity under a second backward difference: fix μ=(2) and test every outer λ with 13≤λ₁≤16, at least five rows, and at least three removable corners.",
    "why": "Every such straight shape starts with two forced cells: (1,1) is the unique minimum, then (1,2) is the unique minimum. Writing F=Ω_{λ/∅}, summing over each minimum's label gives Ω_{λ/(2)}(t)=F(t)−2F(t−1)+F(t−2). Straight-shape positivity does not by itself control this difference.",
    "compute": "One zeta sweep from ∅ on the 65,536 strict diagrams of side 16 gives the Newton coefficients of every F: iterate Z−I through degree 136, computing each zeta transform by cover additions ordered by the added cell in row-major order. Precompute the Newton-basis derivative weights at 0, −1 and −2 and accumulate the three derivatives exactly.",
    "progress_signal": "Rank shapes by the exact deficit F′(0)−2F′(−1)+F′(−2), not by the size of the straight slope. A negative deficit is the requested coefficient; verify it by a descent DP directly on λ/(2). A nonnegative minimum rules out this entire filtered class and leaves the existing evidence favoring the conjecture."
  }
]
