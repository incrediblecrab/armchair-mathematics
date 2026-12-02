{
  "action": "team",
  "reason": "The rank-four cover failure already occurs in affine A₂. Write w=ud and x=vd, with u=(abc)⁴ and v=bcac. Since d is absent from u, the subword criterion gives I_w=I_u ⊔ I_u d. Strong exchange shows that the only reflection edges between layers are z↔zd: deleting any letter other than the final d stays in the upper layer. Thus q_w(zd)=q_u(z), and since c commutes with d, zd is {c,d}-maximal exactly when z is {c}-maximal. This separates three genuinely different tests.",
  "hypothesis": {
    "idea": "Test whether the last eligible witness disappears at an off-spiral affine A₂ top, after changing the braid used by its label cac, or at a genuinely rank-four symmetric top with a nonfixed source.",
    "why": "The spiral search varied length but not direction. Changing m_ac tests whether the surviving witness depends on the braid cac=aca. The fixed-top search excluded nonfixed sources, where symmetry need not pair witnesses above the same x.",
    "compute": "In parallel: (1) exhaust affine A₂ tops through length 48 with J={c}, including nonspiral tops; (2) use the crystallographic triangle (m_ab,m_bc,m_ac)=(3,3,∞), first testing x=bcac against w=(abc)^k, then exhausting {c}-maximal tops through length 16; (3) revisit the c↔d-fixed rank-four tops through length 22 in increasing length, testing one x per nonfixed orbit and prioritizing tops whose minimal coset representative uses all four generators. In each branch, detect positivity above x independently of adjacency. For any failure, return reduced words for x,w and a positive z, plus the full degrees at z, x, and every actual eligible upward reflection product, with no jump cutoff."
  }
}
