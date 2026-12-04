{
  "action": "deepen",
  "reason": "The finite-mode exclusion leaves open whether infinitely many near-resonant harmonics can supply the required torque without any one harmonic staying resonant. Test that possibility before constructing a singular swirl core.",
  "direction": "notP",
  "hypothesis": {
    "idea": "For a smooth periodic wave at a nondegenerate maximizing ring, nonzero limiting torque density requires one fixed time–azimuthal harmonic to be exactly resonant on every sufficiently near-maximal regular level.",
    "why": "Time and azimuthal averaging diagonalize the quadratic torque. If the harmonic expansion converges uniformly after one spatial derivative, nonzero torque density at the ring selects a single harmonic with nonzero density there. The displacement inverse then needs to be tested only for that harmonic, not uniformly over small divisors.",
    "compute": "Bound the torque tail in C⁰ by the C¹ Fourier tail of the wave. For the selected harmonic, use coarea to show its normalized level average stays nonzero as a approaches M. Apply the localized detuning identity on any detuned subinterval; if it contradicts that average, use the nonzero limiting meridional frequency to show the resonant meridional index cannot switch. This would give an interval identity for a candidate core, stronger than double tuning at the ring alone."
  }
}
