[
  {
    "idea": "Test the first branching point of a shifted trapezoid. Take λ=(a+b−1,a+b−3,…,b−a+1), with 4≤a≤6, a≤b and 10≤a+b−1≤16. Target μ=(3,1), using μ=(3) and μ=(2,1) as controls.",
    "why": "Write Ω_μ(t)=|ShPP_{λ/μ}(t−1)| and L_μ=[t]Ω_μ. The first two least cells are forced; removing them exposes two incomparable minima. Inclusion–exclusion on which minimum receives label 1 gives Δ³Ω_∅=Ω_(3)+Ω_(2,1)−Ω_(3,1), where Δf(t)=f(t)−f(t−1). This gives a sign threshold, not just a trend toward zero.",
    "compute": "The trapezoid product is Ω_∅(t)=∏_{i=1}^a∏_{j=1}^b(t+i+j−2)/(i+j−1). It has double or higher zeros at −1, −2 and −3, so [t]Δ³Ω_∅=Ω_∅′(0)=(a−1)!(b−1)!/(a+b−1)!. For each λ, one reverse containment-chain computation gives the strict-chain counts for all three inner endpoints.",
    "progress_signal": "The exact ratio (L_(3)+L_(2,1))/Ω_∅′(0) is below 1 if and only if (λ,(3,1)) is a counterexample. Verify any crossing directly by the signed chain sum for μ=(3,1); otherwise report the minimum ratio."
  },
  {
    "idea": "Test whether deleting one bottom-left cell from an ordinary skew shape can reverse its linear sign. Use λ=(3s+8,2s+6,2s+1,s+3,s), μ=(2s+2+e,s+1,2), with s∈{4,8,12,16} and e∈{−2,0,2}.",
    "why": "The shifted shape P has exactly two diagonal cells. Adding y=(5,4) makes an ordinary skew shape Q, whose positivity is known. Every filling of P extends uniquely to a filling of Q with y equal to (5,5): the cell above y is already bounded by (5,5) through (4,5). Thus the target is exactly the equality case, not a polynomial counting violations.",
    "compute": "For row intervals [l_i,r_i] of Q and labels 1,…,t, use north/east paths from (l_i−1−i,i) to (r_i−i,t+i−1). For u=1,…,t, pin the bottom path's prefix through its first two east steps, both at height u+4. Delete the prefix vertices except its endpoint, use that endpoint as the new source, and take the 5-by-5 determinant of single-path counts. Summing over u gives Ω_P(t). Interpolate at t=0,…,|P|; the unpinned determinant gives Ω_Q.",
    "progress_signal": "Compare [t](Ω_Q−Ω_P) with [t]Ω_Q at the same parameters. Only an excess certifies a negative linear coefficient of P. Save the integer evaluations and verify any crossing using c_k=Δ_forward^k Ω_P(0) and the signed chain sum."
  },
  {
    "idea": "Search self-dual intervals with many ideals near the middle rank. For N∈{12,14,16}, let ν* be the decreasing list of parts in {1,…,N} absent from ν. Take λ=μ*, with N absent from μ, μ⊆λ, and ℓ(μ)=(N−4)/2. For example, N=12 and μ=(10,7,4,1) give λ=(12,11,9,8,6,5,3,2).",
    "why": "These intervals have four surviving diagonal cells. Reflection across the anti-diagonal exchanges their boundaries, pairing the two halves of every multichain cut. This gives a direct test at positive rational label counts: if the interior cuts contribute more than the whole interval at twice the argument, the order polynomial itself is negative.",
    "compute": "Keep connected intervals with at most 2,048 ideals; for each N test the 12 with the most ideals of size |μ|+floor((|λ|−|μ|)/2). From one strict-chain sweep starting at μ, form f_ν(q)=Σ_k c_k(μ,ν) binom(q,k). For q=1/2,1/4,1/8,1/16 compute the exact margin f_λ(2q)−Σ_{μ<ν<λ} f_ν(q)f_{ν*}(q). By multichain convolution this equals 2f_λ(q), with f_λ(1)=1 as the first control.",
    "progress_signal": "A negative margin gives an explicit positive rational q with Ω_{λ/μ}(q)<0. Expand the saved binomial sum to identify a negative coefficient; it need not be linear for that same interval. If every margin is nonnegative, still check [t]f_λ directly, since four sample points can miss negativity nearer zero."
  }
]
