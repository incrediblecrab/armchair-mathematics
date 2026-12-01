{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 13.9 (Master-identity criterion). A graph matrix M (G) is both always-integral and spectrally determining for threshold graphs if and only if M (G) is an affine function of L(G) and J alone (i.e. M (G) = αL(G) + βJ + γI for scalars α, β, γ, as is the case for L itself and, via Proposition 7.3, for DL ).",
  "reason": "Section 2 fixes the domain (“Throughout, G is a connected threshold graph on n vertices”), and Proposition 7.3 confirms the order-dependent example “DL (G) = 2nI − 2J − L(G).” Conjecture 13.9 says “for scalars α, β, γ” without excluding zero, so the fixed integer triple (0,0,1) gives M(G) = I at every order. The additions 01 produce a path with degrees (1,1,2), while 11 produces a triangle with degrees (2,2,2): both are connected threshold graphs, and their different degrees rule out isomorphism. Both matrices are I₃ with characteristic polynomial (x−1)³, so the affine rule is always integral but not spectrally determining, disproving the “if” direction. Section 1.2 says “we pose several concrete conjectures throughout the paper” and names “a master-identity criterion (Conjecture 13.9)”; no prior source or identity-rule exception is given for this conjecture.",
  "check_next": "No further search is needed for v1. Requiring α ≠ 0 would exclude this witness, but would change the quoted conjecture."
}
