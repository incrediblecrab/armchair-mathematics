[
  {
    "idea": "For P, build certified covers of initial data, rather than certify individual trajectories. By velocity–time scaling, it suffices to treat the class ‖A³u₀‖₂ ≤ 1, where A = 1 − Δ + |x|². Admissibility makes this norm finite.",
    "why": "This class is precompact in H⁴. A finite cover on each integer time horizon would suffice: H⁴ continuation propagates the higher regularity of each smooth datum, and energy conservation supplies the strict bound E₀ + 1. Merely proving existence for a dense set of centers would not suffice.",
    "compute": "Cut off the Hermite expansion at eigenvalue N, then apply the Leray projection to restore incompressibility. Certify the discarded H⁴ norm is at most C/N. For a divergence-free approximate trajectory U with projected Euler residual R, bound the H⁴ error by the scalar inequality e′ ≤ C‖U‖H⁵ e + Ce² + ‖R‖H⁴, initializing e with both the coefficient-box radius and the tail.",
    "progress_signal": "Certify an explicit time interval for an entire coefficient box, including every admissible infinite tail. This tests the covering method; obtaining covers for arbitrarily long horizons is the unresolved step."
  },
  {
    "idea": "For ¬P, construct a non-axisymmetric Fourier-packet cascade from an actual Schwartz velocity. Use carriers k₁ = (1,0,0), k₂ = (0,2,0), k₃ = (0,0,3). Around each ±kⱼ place opposite imaginary copies of a real even smooth compactly supported bump with transverse polarization, then apply the Leray projection. With narrow supports this gives real, odd, admissible data.",
    "why": "The interactions kᵢ + kⱼ and kᵢ − kⱼ can recombine at 2kᵢ, reproducing the carrier geometry one octave higher. Oddness pins a stagnation point on the classical branch. The question is whether signed contributions reinforce a derivative there, not merely whether high-frequency energy appears.",
    "compute": "Compute the first three time derivatives from the full Euler convolution, retaining all intermediate modes. Search rational transverse polarizations for a nonzero signed contribution from the doubled packets to a specified entry of Du(0). For a successful choice, bound the finite-width error and short-time Taylor remainder.",
    "progress_signal": "A certified signed gain at positive time, or an exact cancellation ruling out the proposed transfer, settles the first test. A counterexample would still require repeatable gains on summable time intervals, control of cancellation by other packets, and comparison with every candidate EulerGlobalSol."
  },
  {
    "idea": "Reduce the comparison problem to a precise energy-flux question at spatial infinity, without assuming pressure decay for EulerGlobalSol.",
    "why": "A singular classical branch does not by itself refute P unless every proposed global solution agrees with it beforehand. The formal bound gives an arbitrary energy ceiling, not the energy inequality needed for the usual comparison argument.",
    "compute": "First prove in Lean that for compactly supported smooth solenoidal φ and 0 ≤ s ≤ t, |⟨v(t)−v(s),φ⟩| ≤ E(t−s)‖Dφ‖∞; pressure cancels before any limit. Extend the test to a strong solution U with the same datum. For w = v−U and D(t) = ‖v(t)‖₂²−‖u₀‖₂², target the exact identity ‖w(t)‖₂² = D(t) − 2∫₀ᵗ∫ w·((w·∇)U). Independently identify D(t) by integrating the local energy law against expanding spatial cutoffs.",
    "progress_signal": "The compact-test estimate is a standalone formal milestone. The identity would show exactly why ruling out positive net energy influx, D(t) ≤ 0 at every preterminal time, gives comparison by Grönwall. It does not presume that influx has been ruled out."
  }
]
