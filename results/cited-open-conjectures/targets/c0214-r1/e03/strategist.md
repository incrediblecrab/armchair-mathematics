[
  {
    "idea": "Test shapes with one least cell and many maximal cells. Take μ=(d,d−1,…,1), d∈{3,4,5}, and every strict λ containing μ with 10≤λ₁≤14, at least d+3 rows, and at least four maximal cells in the skew shape P.",
    "why": "The least cell is x=(1,d+1). Removing it gives Q with Ω_P(t)=Σ_{j=1}^t Ω_Q(j), by conditioning on the label of x. This summation can reverse the linear sign: for a four-element antichain it sends t⁴ to a polynomial with linear coefficient −1/30. The antichain is a calibration, not a claimed shifted example.",
    "compute": "For each d, add x to μ to obtain μ′=(d+1,d−1,…,1). Compute strict-chain counts c_s from μ′ to all λ in one sweep per chain length on the 2¹⁴ strict partitions. Since summing binom(j,s) gives binom(t+1,s+1) for s≥1, the exact target is L_P=Σ_s (−1)^(s−1)c_s/[s(s+1)].",
    "progress_signal": "Compare L_P with L_Q=Σ_s (−1)^(s−1)c_s/s for the same endpoint. L_Q≥0>L_P would isolate the sign reversal at the added cell; λ, d and the integer vector c_s certify it."
  },
  {
    "idea": "Join a rectangle to a shifted shape by exactly two parallel inequalities. Use β∈{(7,5,3,1),(8,7,4,2),(8,6,5,3,1)}, r∈{2,3}, w∈{3,5,7}, and C=r+β₁−1. Set λ=(C+w−1,…,C+w−r,β₁,β₂,…) and μ=(C−1,…,C−r).",
    "why": "The upper rectangle and lower shifted shape meet in columns C and C+1. Unlike a one-column join, dropping either inequality does not disconnect the pieces. Inclusion–exclusion therefore leaves three potentially competing linear terms rather than just one.",
    "compute": "Let F₁,F₂ count fillings of the separate pieces that strictly violate the first or second seam inequality, respectively, and F₁₂ those violating both. The unconstrained product has zero linear term, so L_P=[t](F₁₂−F₁−F₂). Evaluate each count at t=0,…,|P| by sweeping pairs of order ideals one label at a time: add upper cells first, allowing a constrained upper seam cell only if its lower partner was present before this label; then add lower cells. There are at most binom(10,3)·2⁸=30,720 ideal pairs per shape.",
    "progress_signal": "The exact crossing condition is [t]F₁₂<[t]F₁+[t]F₂. For any crossing, retain the endpoints and independently compute strict-chain counts on the original weakly ordered shape, without reversed inequalities."
  },
  {
    "idea": "Test simultaneous dilation of two coordinates of the irregular seed (8,6,5,3,1)/(5,2). Choose 1≤p<q≤8 and s∈{2,3,4}. Replace each index i by a consecutive block Bᵢ of size s for i=p,q and size one otherwise. Replace each seed cell (i,j) by the cells (a,b) in Bᵢ×Bⱼ with a≤b.",
    "why": "Applying this replacement to both endpoint diagrams preserves shifted ideals. A diagonal cell becomes a triangle, while an off-diagonal cell becomes a rectangle. Relative to the two single-index dilations, the double dilation adds a mixed contribution of exactly (s−1)² cells if (p,q) belongs to the seed and zero otherwise. This gives a control for the interaction, not merely a comparison of larger and smaller shapes.",
    "compute": "Test all 84 double dilations and their single-index controls; the largest staircase has width 14. For m cells and longest chain length h, reciprocity gives roots 0,−1,…,1−h of Ω. Thus G(t)=Ω(t)/binom(t+h−1,h) has degree at most m−h. Compute Ω(j) by ideal multichains at j=1,…,m−h+1, interpolate G(0) exactly, and use [t]Ω=G(0)/h.",
    "progress_signal": "A negative double-dilation coefficient with both single-index controls positive would isolate a two-coordinate failure. The seed, p, q, s, h and integer values Ω(j) give a reproducible certificate. If all 84 are nonnegative, the tested family is excluded; small positive values alone are not evidence of a crossing."
  }
]
