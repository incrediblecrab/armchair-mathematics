{
  "action": "team",
  "reason": "For fixed endpoints, only the largest admissible J needs testing. Take J = D_R(x) ∩ D_R(w), where D_R denotes right descents. Enlarging J to this set keeps both endpoints maximal, leaves all defects unchanged, and can only remove eligible neighbors. This J is spherical since it lies in D_R(w).",
  "hypothesis": {
    "idea": "Test three possible sources of failure in parallel: mixed root lengths in finite B3, B4, and F4; simply laced branching in D4; and long intervals with finite parabolic subgroups in affine C2 and G2.",
    "why": "The signature to seek is q_w(x) = 0 below a positive-defect vertex, with every positive-defect upward reflection neighbor of x excluded by at least one common right descent.",
    "compute": "Search the finite groups exhaustively and the affine groups through ℓ(w) = 16. Compute degrees in the full interval I_w, not in M_J. For a hit of least ℓ(w), report reduced words for x, w, and a positive-defect witness z; give d_w(x), d_w(z), and the complete list of eligible upward neighbors with their degrees. Include reflection edges of every length jump, not just covers."
  }
}
