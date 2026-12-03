{
  "action": "deepen",
  "reason": "The exact results favor equality, but the exterior calculation closed only the case with one zero residue and two unmarked columns. Two zero residues and three unmarked columns give a new family with a finite search bound and an exact reduction before any rank computation.",
  "hypothesis": {
    "idea": "Test G(17,6), ordered residues (0,0,1,4,9,15), in weight (26+17t,1,1,1), alternating the three singleton rows. Look for a rank gain separately in the two eigenspaces of the swap of the zero-residue columns.",
    "why": "Write z_j for a level increment and f_j for a singleton mark carrying its mandatory factor z_j when ρ_j=0. On occupied triples S the legal module is free over Q[z₁,…,z₆] on f_S, with shifts at most two. At q=0 the six pure power sums act by multiplication, so the classical quotient vanishes above level 15+2=17. Thus t=0,…,17 exhausts this family.",
    "compute": "For occupancy S and actual levels u, rescale coordinates by ∏_{j∉S}(1+q(ρ_j+17u_j)). Each mixed slot then wedges with the constant-in-q vector v_k=Σ_j z_j^(k−[ρ_j=0])f_j. Eliminate f₁ using its unit coefficient in v₁, then quotient by the remaining mixed images. Screen the stacked pure slots at all 18 levels modulo 65537 at q=0,1,7. For any apparent gain, compute the classical rank r over Q and exhibit a nonzero (r+1)-minor of the full legal matrix at the sampled nonzero q modulo 65537. Matching samples alone do not certify equality."
  }
}
