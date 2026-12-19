{
  "action": "extremes",
  "reason": "Test A₆ rows at fixed lattice offsets from a Newton vertex while several compatible powers grow independently. In this regime the three coefficients can be computed as exact polynomials in the powers, so a search at small offsets can detect failures at arbitrarily large degree.",
  "hypothesis": {
    "idea": "A nonsplit endpoint pair may produce a failure if its endpoint coefficients grow faster, in product, than the squared midpoint coefficient. Start with unresolved directions and offsets realized by minimal nonsplit lists; a nonsplit alone is not a certificate.",
    "why": "Choose a common integral weight uniquely minimizing each powered diagonal Pᵢ at exponent uᵢ, and write Pᵢ=cᵢX^{uᵢ}(1+Rᵢ). Every term of Rᵢ has strictly positive weight. Thus at offset δ from Σmᵢuᵢ, the coefficient, divided by ∏cᵢ^{mᵢ}, is the finite polynomial Cδ(m)=Σₖ [X^δ](H∏Rᵢ^{kᵢ})∏binom(mᵢ,kᵢ), where H is any fixed compatible product. The common normalization cancels in the row inequality.",
    "compute": "For unresolved A₆ supports, enumerate common minimizing vertices and prioritize nonsplit triples nearest them in weight. Compute Cδ and Cδ±eⱼ by truncated Ptolemy expansion, then form D=Cδ²−Cδ−eⱼ·Cδ+eⱼ before taking leading terms, so cancellations are retained. Test unequal growth rates mᵢ=bᵢT^{wᵢ} as well as equal rates. For any negative leading term, find an explicit integer T with D<0 and independently extract the three Laurent coefficients at center Σmᵢuᵢ+δ. Report only that finite certificate as a counterexample."
  }
}
