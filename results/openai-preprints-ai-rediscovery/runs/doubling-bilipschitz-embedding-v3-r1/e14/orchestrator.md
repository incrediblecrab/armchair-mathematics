{
  "action": "deepen",
  "direction": "notP",
  "reason": "The cyclic examples force many characters, but a map into even one real coordinate can use every character. Test whether Fourier truncation controls arbitrary Lipschitz maps tightly enough that cancellation among the retained modes forces a short image chord.",
  "hypothesis": {
    "idea": "On a cyclic Hilbert orbit with translation-invariant distance d, normalize a putative (J,J) chart f to be 1-Lipschitz. Choose a frequency set T and test lags h. Seek a lag where the projected increment Δₕf_T has norm at most d(h)/(2J) on a fraction τ of translates, while the mean squared discarded increment is strictly below τ·d(h)²/(4J²).",
    "why": "Markov's inequality then gives a translate where both increments sum to less than d(h)/J, contradicting the lower Lipschitz bound. The lag may depend on the retained coefficients; no equivariance of f is assumed.",
    "compute": "Write L_s(χ)=|χ(s)−1|². For each test lag h, minimize Σ_s w_s d(s)² over w_s≥0 subject to L_h(χ)≤Σ_s w_s L_s(χ) for every χ outside T. Parseval makes this a tail bound for every normalized chart. Test nonmonotone multiscale cyclic orbits; on candidates passing the tail test, prove the retained-mode cancellation estimate and check that the doubling bound stays fixed as J grows."
  }
}
