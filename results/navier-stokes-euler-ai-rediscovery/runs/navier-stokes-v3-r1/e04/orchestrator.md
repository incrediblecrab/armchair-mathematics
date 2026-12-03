{
  "action": "deepen",
  "reason": "The restart bound forces the unweighted Fourier norm to grow, but does not locate that growth. Seek a lower bound on the scale-invariant high-frequency tail at every sufficiently late time, without assuming a limiting profile.",
  "direction": "bound",
  "hypothesis": {
    "idea": "On a Fourier mild branch with finite maximal time T and M = sup ‖v(t)‖₂ > 0, prove that ∫_{|ξ|>R} |v̂(ξ,t)|/|ξ| dξ ≥ cν for R = c′(ν/((T−t)M²))^(1/3) and all t sufficiently close to T.",
    "why": "In L² in time of W(u)=‖û‖₁, the free heat evolution above R costs at most (2ν)⁻¹ᐟ² times the weighted tail. Below R it costs at most C√h R³ᐟ²M on an interval of length h. Thus a small tail at even one late time could permit restart beyond T.",
    "compute": "Take h=2(T−t). Use ‖|ξ| exp(−ντ|ξ|²)‖_{L²(τ≥0)}=(2ν)⁻¹ᐟ² for ξ≠0 and Minkowski to bound the projected bilinear Duhamel operator in L²_t W. Bound the force contribution by h³ᐟ² sup W(f), track the contraction threshold, and prove that the restarted solution agrees with and continues the original smooth branch."
  }
}
