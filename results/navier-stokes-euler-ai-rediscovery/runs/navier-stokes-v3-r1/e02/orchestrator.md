{
  "action": "deepen",
  "reason": "The energy estimate controls the velocity in L², but does not say when a smooth solution can be continued. A quantitative continuation criterion would identify a necessary blowup rate for arbitrary admissible data, without assuming a self-similar profile.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Use the spatial Fourier norm W(u) = ∫ |û(ξ)| dξ. From time t, seek a mild solution on [t,t+h] whenever C√(h/ν)(W(v(t)) + hF) < 1, where F bounds W(f(s)) on that interval.",
    "why": "The Leray projection has multiplier norm at most one, the heat gradient multiplier is bounded by C/√(νs), and Fourier convolution gives W(u⊗v) ≤ C W(u)W(v). These estimates give a contraction with constants independent of t and of the frequency distribution.",
    "compute": "First bound W uniformly for admissible force slices using the spatial L¹ norms of f and Δ²f, splitting at |ξ| = 1. Prove the restart estimate and its compatibility with smooth finite-energy solutions. At a finite maximal time T, take h = T−t to deduce W(v(t)) ≥ c√(ν/(T−t)) − (T−t)F. This is a necessary rate, not an exclusion of blowup."
  }
}
