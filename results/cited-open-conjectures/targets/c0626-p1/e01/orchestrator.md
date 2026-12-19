{
  "action": "swarm",
  "reason": "Start with groups whose Davenport constant is exact. A single sequence of length kn+D(G)−1 missing a kn-term zero sum refutes the conjecture for any k≥⌈D(G)/n⌉; there is no need to compute ℓ(G).",
  "hypothesis": {
    "idea": "Search first at k=⌈D(G)/n⌉ in elementary abelian groups, using binary codes for exponent 2 and multiplicity searches for odd primes. Independently test mixed p-groups with the same exponent.",
    "why": "For G=C₂ʳ, a sequence is the column list of a binary matrix, and a 2k-term zero sum is exactly a kernel word of weight 2k. This gives a structured search distinct from enumerating sequences.",
    "compute": "For each candidate, record G, k, and the multiplicities m_g. Certify the obstruction by computing [x^(kn)e_0]∏_g(1+x e_g)^(m_g) in ℤ[G][x], where e_g e_h=e_(g+h). Require coefficient zero and verify ∑m_g=kn+D(G)−1 using D(⊕ᵢ C_(p^aᵢ))=1+∑ᵢ(p^aᵢ−1)."
  }
}
