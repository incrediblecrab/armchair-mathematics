{
  "action": "deepen",
  "reason": "The Fourier restart bound allows its obstruction to be spread over many shells, and the regeneration estimate loses the sign of energy transfer. A local restart in a different norm could force one energetic shell and thereby detect signed flux into high frequencies.",
  "direction": "bound",
  "hypothesis": {
    "idea": "If the smooth branch breaks down at T, then at every sufficiently late t some dyadic shell of frequency λ has kinetic energy at least cν²/λ. The high-pass energy identity should then force positive nonlinear energy flux of order ν³λ across λ/2 at a nearby earlier time.",
    "why": "Smallness of sup_j 2^(j/2)‖P_j v‖₂ controls weak L³ and hence the Koch–Tataru restart norm. Unlike the previous square-sum estimate, failure of this smallness detects a single shell without assuming a bound on total χ.",
    "compute": "Set s=T−t and M=sup‖v‖₂. On a restart interval of length 2s, bound the low-frequency local BMO⁻¹ cost by C√(νs)MR^(3/2); choose R=c(ν/(sM²))^(1/3). Bound the high-frequency cost by the dyadic supremum and show the projected force cost vanishes as s→0. Check overlap uniqueness. For the detected λ≳R, integrate the exact energy identity above λ/2 with backward weight exp(−2ν(λ/2)²(t−τ)). Use a window of length C log(2+λM²/ν²)/(νλ²) to suppress the old energy, and force decay to isolate the signed nonlinear flux."
  }
}
