{
  "action": "deepen",
  "reason": "Test a resonance where a vanishing Schur coefficient cannot be discarded: rectangle complementation divides it by a simple zero. The surviving coefficient depends on a derivative, whose sign is not determined by the positive specialization data.",
  "hypothesis": {
    "idea": "Take complements in the five-row rectangle of width 4h. For h≥2, the complement of θ=(4h,3h+1,3h+1) is μ=(4h,4h,h−1,h−1). Start with h=2, μ=(8,8,1,1), and test every four- and five-row Schur target in the rectangle.",
    "why": "Write cρ for the product in (1.1). In five variables, Macdonald and Schur complementation give [sλ]Jμ=(cμ/cθ)[sλᶜ]Jθ. By principal specialization, cμ/cθ equals the ratio, for ρ=μ over ρ=θ, of ∏ᵢ∏_{j=0}^{ρᵢ−1}(1−qʲt^{6−i}). After common factors cancel, the denominator contains 1−q^{3h}t³ exactly once and no remaining numerator factor vanishes at t=q^(−h). Thus the sign test is on the first-order term, not on the zero itself.",
    "compute": "For h=2, extract the generic Schur coefficients of Jθ by horizontal-strip branching and Vandermonde extraction. Cancel the simple pole exactly before specializing, divide by (q−1)^|μ|, and inspect every Laurent coefficient. Repeat at h=3 if the first case is positive. Verify any negative entry directly from Jμ, reporting μ, h, λ, the q-shift, degree, and exact coefficient."
  }
}
