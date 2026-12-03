{
  "action": "deepen",
  "reason": "A weighted support-mix failure can refute P even when the gate itself has singleton sum below √d. Unequal recursion depths turn the weighted gain into an ordinary singleton-sum gain. This makes the positive certificate a counterexample search criterion, not just a sufficient condition.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Find a Boolean gate with singleton coefficients aᵢ and nonnegative rational weights rᵢ such that (∑ᵢ |aᵢ|rᵢ)² > max over nonzero Fourier supports S of ∑ᵢ∈S rᵢ². Balance is unnecessary: g(x,z)=z f(zx) is balanced, preserves the original singleton coefficients, and preserves every support cost when z has weight zero.",
    "why": "Flip inputs to make singleton coefficients nonnegative. By strictness, rescale and approximate the weights by λ^(−kᵢ), with λ>1 and positive integer delays kᵢ, so every support has squared cost at most 1 while ∑ᵢ aᵢ λ^(−kᵢ)>1. Choose β>λ close enough that ∑ᵢ aᵢ β^(−kᵢ)≥1. Build Fₜ by feeding the balanced gate disjoint copies of Fₜ₋ₖᵢ, using dictators for t≤0. Balance gives the exact recurrence Lₜ=∑ᵢ aᵢ Lₜ₋ₖᵢ; substitution bounds degree by max_S ∑ᵢ∈S dₜ₋ₖᵢ. Induction gives Lₜ≥cβᵗ and dₜ≤Kλ²ᵗ, contradicting P.",
    "compute": "Search nonthreshold gates, prioritizing sparse Walsh spectra under invertible binary changes of coordinates: these reuse known Boolean truth tables while changing which masks are singletons and which supports are maximal. Skip full-support masks by Parseval. For each remaining spectrum maximize ∑ᵢ |aᵢ|rᵢ subject to ∑ᵢ∈S rᵢ²≤1 for every maximal support. Rationalize any candidate and check the strict squared inequality exactly before formalizing the recursion."
  }
}
