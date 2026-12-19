{
  "action": "deepen",
  "reason": "Test excess budget three on Vámos. Budget two produced an exactly nef family with negative Euler sign but zero volume. The next budget can be searched for all marked heights at once, rather than only at a=13.",
  "hypothesis": {
    "idea": "For skew marks A=15 and B=37, seek D=R+uY_A+vY_B with u,v≥2, a_R=3, and b_R(A)=b_R(B)=0. Require D, not R, to be nef.",
    "why": "For T=A,B, let m_T sum binom(c_R(H),2) over planes containing T and binom(b_R(L),2) over lines sharing no plane with T. Expanding the rank-four formulas gives P(D)=P(R)+(1−m_A)u+(1−m_B)v+2uv. Volume is also affine in each mark separately, with mixed term 18uv. Thus each residual profile has only finitely many rows or columns where P<0 is possible.",
    "compute": "Derive the budget-three residual bounds from interval packing, then enumerate residual profiles up to mark symmetry. For each surviving row or column, fix one mark: V≥1, P≤−1, and all interval-witness constraints are then linear in the other mark and the witness weights. Project exactly and test whether the feasible interval contains an integer. Verify any hit independently in the Chow and K-rings."
  }
}
