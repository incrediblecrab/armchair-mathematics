{
  "action": "deepen",
  "reason": "Test two-bit lifts in C₂²⊕C₄³ without requiring a one-bit-avoiding prefix. Five projected values spanning C₄³ give a tractable search: at most 60·C(22,4)=438,900 normalized projections before symmetry reduction, with an exact linear test for the second bit.",
  "hypothesis": {
    "idea": "A length-23 counterexample may project onto an affine basis plus one point: {0,e₁,e₂,e₃,v} in C₄³. Test every fifth point v and every positive multiplicity vector totaling 23. Here D=12 and k₀=3, so N₁₂=0 is decisive.",
    "why": "Fix the first bit by enumerating its number of ones at each projected value; it need not avoid any zero sum. This splits the sequence into at most ten cells of identical first-bit projections. If a projected 12-sum uses a cell partially, swapping a selected index with an unselected one forces their second bits to agree in any avoiding lift. If a cell is never used partially, only its total second-bit parity matters.",
    "compute": "Enumerate all bounded cell-count vectors of length 12 summing to zero in C₂⊕C₄³. For each vector impose second-bit sum 1 over F₂: use count parity times the common bit for a cell ever used partially, and the free total parity for a full cell never used partially. This system is necessary and sufficient, including for even-sized cells. Reconstruct any feasible labeling and verify N₁₂=0 by indexed coefficient DP; otherwise report the five-point spanning-family exclusion."
  }
}
