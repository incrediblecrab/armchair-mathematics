{
  "action": "deepen",
  "direction": "P",
  "reason": "For a Fourier–Galerkin trial, the initial error and projected equation defect lie above the cutoff. The previous growth estimate charges them immediately at the worst amplification rate of any error. Test whether viscosity damps the actual defect before it reaches the growing modes.",
  "hypothesis": {
    "idea": "Solve the forced linearized equation about the Galerkin trial first, then use its response as the first correction in a nonlinear continuation certificate.",
    "why": "An error mode above N cannot interact with a trial mode below N/2 to produce output below N/2 in one step. Direct transfer therefore requires the trial's near-cutoff tail; repeated transfer through intermediate frequencies must compete with viscous damping.",
    "compute": "Derive a dyadic Duhamel bound for the linear response in spacetime L⁵ that separates direct transfer from paths through intermediate shells. Use the resulting response and its quadratic residual to give an explicit sufficient condition for continuation through the restart deadline. Identify which near-cutoff quantity, if any, remains uncontrolled by Galerkin energy and dissipation."
  }
}
