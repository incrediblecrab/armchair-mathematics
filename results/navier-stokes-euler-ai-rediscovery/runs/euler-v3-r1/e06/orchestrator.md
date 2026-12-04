{
  "action": "deepen",
  "reason": "Pursue `P` through cumulative stretching on material vortex lines. The shell examples defeat an instantaneous strain bound, but they do not show that a vortex line can double its length repeatedly in summable time.",
  "direction": "P",
  "hypothesis": {
    "idea": "Test whether averaging the exact vortex-line length balance over a material tube gives a lower bound on the time between successive doublings of maximum vorticity.",
    "why": "For a material vortex-line segment of length L, unit tangent ξ and arclength s, L′ = [v·ξ] − ∫ v·∂ₛξ ds. This removes the velocity gradient from the growth law. The identity ∂ₛ log|ω| = −div ξ quantifies the separate cost of comparing the peak vorticity to vorticity along the segment.",
    "compute": "At each first doubling time, choose a segment through a vorticity maximizer and pull it back to the preceding doubling time. Derive the length-ratio bound with its explicit ∫|div ξ| ds cost. Average the length balance over neighboring lines using conserved vorticity flux, retaining the tube flux, endpoint terms and curvature term explicitly. Test whether the resulting lower bounds on doubling times have divergent sum for one fixed datum. A bound that degenerates as the selected tube flux tends to zero does not establish continuation."
  }
}
