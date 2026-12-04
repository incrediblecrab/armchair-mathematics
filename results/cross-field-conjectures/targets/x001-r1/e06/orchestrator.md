{
  "action": "deepen",
  "reason": "Test whether coupling several CHSH planes through a shared axis produces a rank-three violation. This goes beyond the six-row family while keeping exact classical optimization cheap: the eightfold-symmetric test needs only 4,096 Alice sign assignments after removing antipodal duplicates and fixing the pole sign.",
  "hypothesis": {
    "idea": "Use Alice settings on a pole, an equatorial regular k-gon, and one regular k-gon at a nonzero latitude, for k=4,8. Give Bob several latitude rings at azimuthal offsets 0 and π/k. Test every axial witness W=diag(a,b,b) with a²+2b²=1, rather than sampling tilts.",
    "why": "The equatorial settings include exact CHSH equality at a=0. The off-equator rings test whether correlations along the pole can push the score above 1. Simultaneous dihedral averaging preserves every axial score and cannot increase β_C, so restricting M to orbit-constant entries loses nothing for this test.",
    "compute": "Budget 30 runs. Parameterize ring height and radius by ((1−t²)/(1+t²),2t/(1+t²)); try Alice t=1/8,1/4,1/2,3/4,7/8 and include all these rings plus the equator and pole for Bob. For H=UᵀMV put A=H₁₁ and B=H₂₂+H₃₃. Dihedral symmetry gives H=diag(A,B/2,B/2), so the exact target is A²+B²/2>1. Trace the projected (A,B) polygon for β_C≤1 by support LPs, separating constraints via max_s ‖Mᵀs‖₁. Prioritize vertices adjacent to equatorial CHSH equality. For any strict excess, recover rational orbit coefficients, enumerate β_C exactly, and verify A²+B²/2>β_C² with the algebraic ring coordinates."
  }
}
