{
  "action": "deepen",
  "reason": "The first-row certificate leaves the second row bounded. Extending two rows together makes λ₂ arbitrarily large while keeping the interaction with the core small enough to compute exactly.",
  "hypothesis": {
    "idea": "Test λ(L)=(r+1+L,r+L,ν) with ν₁<r and fixed μ⊆λ(0). Keep both rightmost core cells in the skew shape. The appended 2-by-L rectangle now has two attachment values, rather than the single value covered by the previous certificate.",
    "why": "If the upper and lower attachment entries are u≤v, put A=t−v and B=t−u. The exact number of tail completions is binom(A+L−1,L)binom(B+L,L)−binom(A+L,L+1)binom(B+L−1,L−1). Rotating and complementing the tail, then adding the row index, gives a two-row semistandard tableau with row bounds A and B+1, yielding this determinant.",
    "compute": "Start with connected cores for 3≤r≤6 and L≥1 such that 9≤r+L≤32. Refine core chains by the steps when the two attachment cells appear, allowing equal steps. Sum the completion count over their labels to obtain F_L(t) at t=1,…,d, where d is the extended cell count. With F_L(0)=0, compute H=Σ_{k=1}^d (−1)^(k−1)Δ^kF_L(0)/k exactly. For any H<0, independently enumerate unrefined strict-chain counts on the extended interval and report λ, μ, and the negative rational H."
  }
}
