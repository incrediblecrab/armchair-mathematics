{
  "action": "team",
  "reason": "A rank increase at a single integer value of q certifies a rank increase for formal q if the corresponding minor exceeds the exact classical rank. Column degrees modulo m are preserved by every operator, so one can search small blocks without losing a counterexample.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: mixed column residues for G(2,3) and G(3,3) with ℓ=2; three-row multidegrees for the same groups with ℓ=3; and the residue-free control G(1,4) with ℓ=2. Prioritize blocks with a nonzero classical kernel where operators of both orders m and 2m act.",
    "why": "In the divided-power basis a column contribution has weight 1+q times the residual column degree, meaning precisely 1+q(|a_j|−|d|). A diagonal rescaling by column degrees removes these weights for all order-m operators simultaneously, but need not remove them for order 2m. Mixed residues are therefore a targeted place to look for broken classical dependencies.",
    "compute": "Fix a row multidegree and an ordered column-residue vector. Stack all operators with positive |d| divisible by m that fit the multidegree. For exponent matrix A, each eligible column j contributes 1+q(|a_j|−|d|) in row (d,A−d e_jᵀ). Compute r=rank_Q M(0), then seek an (r+1)-minor of M(1) nonzero modulo a prime. Retain the block parameters, exact classical rank certificate, minor indices, prime, and determinant residue. No other block can offset this rank gain, since specialization at zero cannot increase rank."
  }
}
