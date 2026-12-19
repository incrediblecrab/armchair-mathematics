{
  "action": "deepen",
  "reason": "Alternating the singleton rows gives an untested sector where one diagonal basis change makes every generator involving a singleton row exactly classical, at every order. This isolates a smaller rank problem than the marked-relation test.",
  "hypothesis": {
    "idea": "Test for rank loss in multidegrees (D,1^b), alternating in the b singleton rows, starting with b=n−2. This is a direct summand of the original multidegree, so a rank increase here certifies a counterexample.",
    "why": "Represent a basis vector by x^a θ_S with exterior variables θ_j, and put B_j=a_j+1_{j∈S}. Conjugate the transpose operators by the diagonal factor ∏_{j∉S}(1+qB_j), on both source and target. A slot raising two singleton rows vanishes by alternation. A slot raising one acts by exterior multiplication at an unoccupied j: removing j from the product cancels its coefficient 1+qB_j exactly. Thus the entire image of these slots is independent of q. For a purely commuting slot of order mk, the conjugated coefficient at j is 1+q(B_j+mk·1_{j∉S}). Only these latter maps need testing.",
    "compute": "Take n=6, b=4, m=17, ordered residues r=(0,1,2,4,8,16). For t=2,…,6 use B_j=r_j+17u_j, Σu_j=t, and D=ΣB_j−4. Quotient the target by the classical exterior-slot image once, then compare the remaining stacked ranks at q=0 and q=1. Certify any increase with an exact classical rank and a larger specialized minor nonzero modulo a prime. If ranks agree, vary the positive residues before increasing t: at fixed zero pattern the compressed basis and exterior quotient are unchanged, so these tests reuse the same reduction."
  }
}
