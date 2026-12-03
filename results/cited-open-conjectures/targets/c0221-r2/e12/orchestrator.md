{
  "action": "deepen",
  "reason": "There is an exact lift for every classical relation that cancels separately in each column, even when it mixes operator orders. Testing whether these and the known Koszul lifts exhaust the relations targets the remaining mixed-row gap directly.",
  "hypothesis": {
    "idea": "In the untested G(3,5) residue block (0,0,1,1,2), columnwise cancellations and Koszul relations together span the classical relation space. If not, only the quotient can obstruct a lift.",
    "why": "On an adjoint source monomial define J_h(e_d X^a)=X^a x_h^d, and let S multiply each monomial by the product over j of (1+q|a_j|), using its column totals. For the stacked adjoint map P_q, one has S_out P_q S_src^{-1}=sum_h (1+q H_h)J_h, where H_h is the output Euler operator in column h: all factors except h cancel. Thus every u in the joint kernel of the J_h lifts exactly as S_src^{-1}u. This requires no regular-sequence assumption.",
    "compute": "Start at bidegree (8,8), then (10,9), splitting by both column swaps and retaining all feasible positive orders divisible by 3. Stack J=(J_1,...,J_5), set A=sum_h J_h, and let K span the classical Koszul relations. Test exactly whether rank(JK)=rank(J)-rank(A). Equality certifies that every relation lifts. If strict, test representatives of ker(A)/(ker(J)+K) for obstruction using the normalized pencil above. Certify any candidate loss with the exact classical rank R and a nonzero (R+1)-minor at rational q; a nonzero determinant residue suffices."
  }
}
