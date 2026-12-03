{
  "action": "team",
  "reason": "Size 13 is the first untested all-k block. Rectangle complementation also lets the existing exact data test much larger shapes without recomputing Macdonald branching. The moving-shape family remains a separate test because its first unresolved offset grows with k.",
  "hypothesis": {
    "idea": "A tall source obtained by rectangle complementation can expose a negative coefficient that its smaller complement did not show.",
    "why": "In N variables, inversion of the variables followed by multiplication by (x₁⋯x_N)^R complements both monic bases in the N-by-R rectangle. Thus their transition coefficient is unchanged, but the normalized integral hook product changes. Positivity need not survive division by the old hook product.",
    "compute": "Run three independent tests: (1) apply the all-k lattice certificate to every untested size-13 pair; (2) for certified small pairs take R=λ₁ and N=ℓ(μ),…,ℓ(μ)+8, set τᶜ=(R−τ_N,…,R−τ₁), and compute C_k(λᶜ,μᶜ)=H_k(λᶜ)C_k(λ,μ)/H_k(λ) by exact division for k=2,…,12, where H_k(τ)=∏_{s∈τ}[k·arm(s)+leg(s)+1]_t; (3) compute the moving family's reversed coefficients at offsets 2m through 4m using the full branching identity, not the truncated congruence. For any negative, record (λ,μ,k,d) and independently recompute [t^d]C_k by Pieri or branching."
  }
}
