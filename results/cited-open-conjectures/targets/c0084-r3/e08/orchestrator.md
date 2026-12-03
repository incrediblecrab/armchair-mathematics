{
  "action": "deepen",
  "reason": "Inserting a branching generator into a commuting cut lowers the top by one cover but can restore several right descents at once. This can disqualify an old detector even when it remains positive and below the new top.",
  "hypothesis": {
    "idea": "In D₆, E₆ and D₇, let c be the trivalent node and A its three neighbors. Write a(U) for the product of the commuting generators in U. Test every top w_B=w₀a(B)s_c a(A∖B), for B⊆A, as a refinement of w=w₀a(A).",
    "why": "Deleting s_c gives w_B⋖w. For B=A, the dual word's right descents change from A to {c}, so all three arm descents become available as maximality requirements. Mixed placements test the arms separately. Unlike adding another commuting cut, this can make the neighbor filter stricter.",
    "compute": "For every u≤w_B compute h_B(u)=#{t∈T:tu≤w and tu≰w_B}. Then q_{w_B}(u)=q_w(u)+1−h_B(u) exactly. Scan every new zero bottom x, not just old near misses; propagate positive witnesses down covers independently. For each flagged x set C=D_R(x)∩D_R(w_B) and enumerate every upward reflection image in M_C below w_B, including long edges. Certify a failure by giving x,w_B,C, a positive witness, and the complete eligible neighbor list with degrees recounted directly."
  }
}
