{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target the triangle-rich K₄-free case by tracking what happens after choosing a vertex for the independent set and deleting its closed neighborhood. The triangle loss has an exact codegree-square term that the edge-only recurrence misses.",
  "hypothesis": {
    "idea": "Track n, the edge count e, and the triangle count T together. Test whether sustained triangle density forces either increasing normalized density nT/e² or enough degree variance to accelerate edge deletion.",
    "why": "Write Δ for the loss on deleting N[v] at a uniform root, d_x for each degree, t_x for its incident triangles, and c_xy for edge codegree. Then n EΔe = Σ_x d_x² − 3T and n EΔT = Σ_x d_x t_x − Σ_xy c_xy². The second identity uses K₄-freeness: no outside vertex sees all three vertices of a triangle. At a D-regular state with T > 0, Cauchy–Schwarz gives −EΔn/n − EΔT/T + 2EΔe/e ≥ (6T/(nD) − 1)/n. This is a linearized drift, not a bound on the actual ratio after deletion.",
    "compute": "First prove both deletion identities in Lean. Then test a finite-step potential against irregular states: can the degree-variance gain in Σ_x d_x² pay for the correlation Σ_x (d_x−d)t_x and the ratio remainder? Require a telescoping inequality that counts selected vertices, or exhibit a K₄-free family that defeats the proposed potential; do not assume successive residual graphs stay regular."
  }
}
