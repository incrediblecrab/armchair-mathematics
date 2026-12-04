{
  "action": "synth",
  "reason": "Combine the restart deadline with the mild-defect certificate. For each datum this targets one finite interval and supplies a specific family of trials. The open question becomes whether at least one cutoff passes the certificate.",
  "direction": "P",
  "hypothesis": {
    "idea": "Choose T beyond the data-dependent restart deadline. On [0,T], test the divergence-free Fourier cutoff flows u_N. Aim to prove that one passing cutoff implies global continuation of the smooth branch, and that if the branch survives through T, every sufficiently large cutoff passes.",
    "why": "The projected equation cancels all retained modes exactly. The discarded nonlinear stress is supported at frequencies N < |ξ| ≤ 2N, so its contribution to the defect can be measured directly rather than estimated by the entire convection term.",
    "compute": "Bound the spacetime L⁵ mild defect by the discarded initial velocity in Ḣ¹ᐟ², projected force in L²_t Ḣ⁻¹ᐟ², and stress in L²_t Ḣ¹ᐟ², tracking viscosity. Compare this bound with the slab tolerance computed from ‖u_N‖₅. For the converse, use cutoff convergence on a regular interval to show the defect vanishes while the tolerance stays positive. Keep this equivalence separate from the unproved assertion that arbitrary admissible data pass."
  }
}
