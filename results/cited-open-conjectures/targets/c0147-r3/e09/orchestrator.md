{
  "action": "deepen",
  "reason": "The evidence favors positivity. A targeted remaining test is the first k at which a Schur shape can contribute: for two-row μ and ℓ(λ)=2k−1, the coefficient vanishes at k−1. At k, finite two-variable orthogonality computes the full polynomial from a narrow band of weights.",
  "hypothesis": {
    "idea": "Test μ=(m+j,m−j) for m=9,12,15 and j=0,1,2, at k=3,4,5, against every dominated λ of length 2k−1.",
    "why": "These λ are absent from every two-row k=2 search. Nearly equal parts of μ make the projection a signed sum of central weights, so it tests cancellations without discarding any contributing terms.",
    "compute": "Set A=(1,q,…,q^(k−1)), S_θ(z)=s_θ(A+zA) using alphabet union, D(z)=∏_{h=0}^{k−1}(1−q^h z)(1−q^h/z), and B(z)=z^{−(m−j)}P_(2j)(1,z^(−1);q,q^k), with P_(0)=1. Put N_θ=CT_z D(z)B(z)S_θ(z). By specialized Cauchy and finite Macdonald orthogonality, the desired polynomial is L N_λ/N_μ, where L=∏_{c∈μ}[arm(c)+k(leg(c)+1)]_q; taking the ratio cancels the norm because [s_μ]P_μ=1. Only z-degrees m−j−k through m+j+k of S_θ enter. Perform exact polynomial division and scan every degree. Independently verify any negative via two-variable triangular Cauchy expansion without the constant-term formula."
  }
}
