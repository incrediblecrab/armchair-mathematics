{
  "action": "deepen",
  "direction": "notP",
  "reason": "The last experiment generated a fourth harmonic, but the second harmonic did not drive its growth. Miller’s Fourier-restricted Euler cascade provides a pattern that iterates in the restricted equation. Test whether it survives removal of the extra Fourier projection.",
  "hypothesis": {
    "idea": "Modes discarded by the restriction may carry appreciable energy without reversing the signed transfer into the next shell during one turnover.",
    "why": "Let F be the full Euler nonlinearity, Π the orthogonal Fourier restriction, and R = (I−Π)F(w) for retained data w. The full and restricted retained velocities agree to first order, but their second derivatives differ by Π DF(w)[R]. Differentiating ⟨w,F(w)⟩ = 0 gives the exact check ⟨w,DF(w)[R]⟩ = −‖R‖². This fixes the total feedback against w, not its component along the growing child mode.",
    "compute": "For two adjacent occupied shells in the restricted cascade, enumerate all sum and difference outputs, including conjugate modes. Compute the signed child component of Π DF(w)[R] relative to the restricted transfer in turnover-time units as the shell index grows. Use a shell-uniform remainder bound to test for positive child gain over a fixed fraction of a turnover, then carry the generated off-set modes into the next interval rather than resetting them. A failed comparison rules out that approximation, not Euler blowup."
  }
}
