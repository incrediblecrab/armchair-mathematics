{
  "action": "deepen",
  "reason": "The partition certificate rules out every K₄-free graph with an independent set meeting all triangles. The complement of C₇ is a small explicit core that has no such set, and every K₄-free extension inherits that obstruction. Its blow-ups alone are settled; adding new vertex types tests a genuinely larger family.",
  "hypothesis": {
    "idea": "A weighted K₄-free extension of the complement of C₇ violates (3). Search over the extension edges as well as the bag sizes, rather than fixing another template in advance.",
    "why": "A positive-semidefinite witness makes the edge search linear and can certify a strict violation using only rational arithmetic. This lets the search delete edges as well as add them, without assuming that s⁺ is edge-monotone.",
    "compute": "Start with 8–16 types, fix the core, and use multiple positive weight starts. For bag sizes w_i and rational row vectors z_i, set n=Σw_i, L=2Σ_{ij∈E}w_iw_j⟨z_i,z_j⟩ and Q=tr((Σ_i w_i z_i z_iᵀ)²). With w,z fixed, maximize L over binary edges subject to at most five edges on every four types. Alternate with weight updates and witness updates from the weighted quotient's positive part. For a strict numerical hit, scale rational weights to positive integers and round the witness to rationals. Report the edges, weights and witness only if L>0 and 9L²>4n²Q exactly: repeating row z_i on its bag gives a PSD Gram matrix X with tr(AX)=L≤√(s⁺Q), while the core triangle and four-type constraints certify ω=3."
  }
}
