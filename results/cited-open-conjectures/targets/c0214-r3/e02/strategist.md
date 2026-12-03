[
  {
    "idea": "Remove the first two cells from a straight shape with many outer corners. Fix μ=(2) and test strict λ with 11≤λ₁≤15 and at least four successive-part gaps of size ≥2, starting with λ=(14,11,9,6,4,1).",
    "why": "The cells (1,1) and (1,2) are successively unique minima. Forcing a unique minimum to have entry zero takes the backward difference of the filling count. Thus, for G(t)=|ShPP_λ(t−1)|, the target polynomial is exactly G(t)−2G(t−1)+G(t−2). Straight-shape positivity does not determine the signs of G′(−1) and G′(−2).",
    "compute": "Compute G(k) for every candidate simultaneously as the ∅ row of Z^k for k=0,…,120, the maximum degree at this bound. Each multiplication is an ideal-lattice zeta transform on at most 2^15 states: process cells in topological order, propagating along covers that add the current cell. Use exact interpolation weights to evaluate the three derivatives.",
    "progress_signal": "A λ satisfying 2G′(−1)>G′(0)+G′(−2) is a counterexample. Record λ and the three rational derivatives; their signed difference is the exact linear coefficient."
  },
  {
    "idea": "Join an a×w rectangle to a shifted staircase of side c across q columns. Take a∈{3,4}, w∈{6,8}, c∈{5,6}, and 3≤q<min(w,c). Set s=a+c−q+1, λ=(s+w−1,…,s+w−a,c,c−1,…,1), and μ=(s−1,…,s−a).",
    "why": "The two blocks impose q simultaneous inequalities across their interface, rather than one attachment inequality. Increasing q compares each existing rectangle entry with an earlier staircase entry and adds another comparison. This strengthens the order without changing the cell count, so overlap can be tested independently of size.",
    "compute": "An ideal is a compatible pair of block ideals, giving at most binom(a+w,a)·2^c≤31,680 states. Start with f₀ concentrated at the empty ideal and iterate fₖ(I)=Σ_{J⊊I}fₖ₋₁(J) by a zeta transform minus the identity. For the full shape P of size d, retain cₖ=fₖ(P) through k=d.",
    "progress_signal": "Compare L(q)=Σₖ₌₁ᵈ(−1)^(k−1)cₖ/k at fixed (a,w,c). A negative value, together with q and its integer chain counts, certifies failure; a decrease that stays positive does not."
  },
  {
    "idea": "Cut equally many ranks from both ends of a shifted staircase, retaining a wide central region. For b=12,…,15 and u=⌊b/2⌋+1,…,⌊b/2⌋+3, set v=2b+2−u and keep exactly the cells 1≤i≤j≤b with u≤i+j≤v. Explicitly, λᵢ=max(0,min(b,v−i)−i+1) and μᵢ=max(0,u−2i).",
    "why": "Both cuts expose antichains, and the retained rank width grows with b rather than staying fixed as in a thin band. Every maximal chain has h=v−u+1 cells. Order-polynomial reciprocity therefore separates the forced roots 0,−1,…,1−h from the factor whose sign actually matters.",
    "compute": "Let d be the cell count and ε=(d−h) mod 2. Reciprocity gives F(t)=[∏_{j=0}^{h−1}(t+j)](2t+h−1)^ε H(t(t+h−1)). Compute F(k) by threshold-ideal chains for k=1,…,1+⌊(d−h)/2⌋. Divide out the displayed factors and interpolate H exactly at the distinct arguments k(k+h−1).",
    "progress_signal": "The linear coefficient is (h−1)!·(h−1)^ε·H(0), so H(0)<0 is decisive. The pair (b,u) and the integer filling counts suffice to reproduce the certificate. Nonnegative results would extend the existing evidence for the conjecture, not prove it."
  }
]
