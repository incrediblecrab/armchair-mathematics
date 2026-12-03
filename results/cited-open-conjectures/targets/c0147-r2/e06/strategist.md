[
  {
    "idea": "Test overlapping dominance transfers: μ=(3p,2p,p), λ=(3p−2,2p−1,p+1,2), for p=6,7,8 and k=2,3,4.",
    "why": "The three dominance-prefix deficits are (2,3,2), so several transfers compete across the middle cut. This is far from first-row saturation: even at k=2 the slack is 2p−3. Yet the exact calculation needs only 36 states, independently of p.",
    "compute": "In four variables put z_i=x_(i+1)/x_i and H=Pμ/x^μ. Solve the standard Macdonald eigenvalue equation for H over Q(q), retaining only z-exponents up to (2,3,2) componentwise and setting H(0)=1. Use the operator Σ_i (∏_{j≠i}(q^k x_i−x_j)/(x_i−x_j)) T_{q,x_i} and eigenvalue Σ_i q^(μ_i+k(4−i)), with μ_4=0. The Weyl alternant gives Fλ exactly as Gμ times [z_1² z_2³ z_3²] of H·∏_{i<j}(1−x_j/x_i).",
    "progress_signal": "Start with μ=(18,12,6), λ=(16,11,7,2), k=2. Record the degree and integer value of any negative coefficient after multiplication by Gμ; a negative intermediate transfer is not a witness."
  },
  {
    "idea": "Test nearly balanced three-column Schur targets λ=(3^a,2,1) against μ=(a,a,4,3,1^(a−4)), for a=4,5,6 and k=3,4.",
    "why": "Here λ′=(a+2,a+1,a). Extracting this Schur coefficient takes an alternating sum of six nearby weight coefficients. That cancellation is absent for the settled single-column target, and the paper’s two-column source theorem does not cover these μ.",
    "compute": "Let Y=y₁+y₂+y₃ and B=1+q+⋯+q^(k−1). Macdonald involution gives (ωJμ)(Y;q,q^k)/(1−q)^n = Eμ·P_{μ′}[BY;q^k,q]. Compute the right side by one-variable interlacing branching on the letters q^j y_i. Retain only the six weights needed for [y₁^(a+4)y₂^(a+2)y₃^a] after multiplication by (y₁−y₂)(y₁−y₃)(y₂−y₃). By reciprocity, exact series through floor(D/2) suffice.",
    "progress_signal": "For a=5, k=3 the seed is μ=(5,5,4,3,1), λ=(3,3,3,3,3,2,1); only degrees 0 through 71 are needed. Check any negative alternant coefficient independently against (2.1). A clean scan excludes all six parameter pairs."
  },
  {
    "idea": "Look for signed interior coefficients through impossible moments at the Jack limit, starting with μ=(6,4,4,3,1) and (6,5,3,2,2), k=2,3, over all dominated non-hook targets.",
    "why": "Even when Fλ(1) and both endpoint coefficients are positive, interior cancellation can make the second and fourth moments incompatible with nonnegative coefficients. This tests many targets without reconstructing any bivariate layers.",
    "compute": "Set q=exp(u) and solve the Schur Gram equations from (2.1) through u⁴ with diagonal Fμ=Gμ. The constant power-sum Gram entries are zρ/k^ℓ(ρ), so the same nonsingular lower block serves at every Taylor order. Let M_j be the jth derivative of exp(−Du/2)Fλ(exp(u)) at zero. Test M₀,M₂,M₄≥0, M₂²≤M₀M₄, and 4M₄≤D²M₂. These follow exactly by treating [q^d]Fλ as masses at d−D/2.",
    "progress_signal": "A failed inequality selects a target for exact recovery: expand its Gram system at q=0, where the Schur Gram matrix is the identity, until a specific negative [q^d]Fλ is obtained. Passing the moment tests does not exclude a counterexample."
  }
]
