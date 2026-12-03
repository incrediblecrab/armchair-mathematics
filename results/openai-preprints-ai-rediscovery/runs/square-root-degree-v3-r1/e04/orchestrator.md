{
  "action": "deepen",
  "reason": "Search biased fixed points using the sum of absolute coordinate derivatives. The scalar derivative tests can miss a gate whose coordinate derivatives cancel. Negating every underlying input of one child reverses its singleton sum without changing its output bias, so those derivatives can be aligned independently at every composition.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Let H(p₁,…,pₙ) be a gate’s output probability on independent Bernoulli inputs. Seek an interior fixed point H(p,…,p)=p with Σᵢ|∂ᵢH(p,…,p)|>√d. More generally, seek nonnegative rational weights r with (Σᵢrᵢ|∂ᵢH|)²>M(r) at that fixed point.",
    "why": "The chain rule gives the aligned gain, while input negations preserve degree. The fixed point need not be dyadic: a monotone binary comparator on O(t) unbiased bits can approximate p closely enough for t levels while retaining a singleton coefficient bounded away from zero. Its degree overhead is only linear in t, so a strict exponential gain survives.",
    "compute": "Start with known cubic gates and their input orientations, then realizable quartics. Compute the coordinate derivative polynomials separately, isolate every interior fixed point, and test the unweighted gain before optimizing weights. Certify a hit by a rational isolating interval and strict rational bounds on gain and support cost; do not discard gates on the basis of the scalar bias profile alone."
  }
}
