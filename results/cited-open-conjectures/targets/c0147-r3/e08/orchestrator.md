{
  "action": "deepen",
  "reason": "At k=2 the Schur alternant cancels the finite Macdonald weight in any rank, not just for two rows. This gives a cheap exact search for large shapes where several terms of opposite sign compete, without a Gram matrix at the full size.",
  "hypothesis": {
    "idea": "Test near-rectangles μ=(m^r)+ν with ν=(4,2,1) or (5,3,1). Target λ for which opposite-sign perfect matchings tie at the lowest q-degree. Unlike the two-row boundary cases, the first nonzero coefficient then depends on more than one contribution.",
    "why": "In r variables, P_μ(y)=(∏y_i)^m P_ν(y). The k=2 Cauchy kernel gives the desired Schur coefficient as L times the ratio of the P_μ projections of s_λ(y,qy) and s_μ(y,qy), where L=∏_{c∈μ}[arm(c)+2(leg(c)+1)]_q. In the finite constant-term projection, the Macdonald weight cancels every cross-pair factor of the Vandermonde on (y₁,qy₁,…,yᵣ,qyᵣ). Only P_ν needs to be computed by Gram–Schmidt.",
    "compute": "Start with r=3,4,5 and 2≤m≤8. For θ padded to 2r parts, set e_i=θ_i+2r−i and S=m+2r−1. For each matching M=((i₁,j₁),…,(iᵣ,jᵣ)) with i_a<j_a, put δ_a=e_{i_a}+e_{j_a}−S. Form T_θ by summing sgn(i₁,j₁,…,iᵣ,jᵣ)·[y^δ]P_ν(y;q,q²)·∏_a(q^{e_{j_a}}−q^{e_{i_a}}), skipping negative δ. The exact polynomial is L T_λ/T_μ. Generate candidates backwards from exponent pairs summing to S+δ_a for δ in the monomial support of P_ν. Search tied opposite-sign cases first, but test the full polynomial, not a partial sum. Independently recompute any negative coefficient from (1.1) and (2.1) at its explicit μ, λ, k=2 and degree."
  }
}
