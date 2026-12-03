{
  "action": "deepen",
  "reason": "A quadratic cylinder parameter can be tested for being a coordinate without finding generators of the transported derivation’s kernel. This gives a dimension-independent case of P and would force every counterexample to have parameter degree at least three under every cylinder isomorphism.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that the conclusion of P holds whenever the cylinder isomorphism e sends Polynomial.X to a polynomial s of total degree at most two.",
    "why": "Write s(x)=c+ℓ(x)+B(x,x)/2 with B symmetric. Transporting ∂/∂w gives D(s)=1, so s has no critical point. Thus −ℓ is outside the image of x↦B(x,·). That image is the annihilator of the radical of B, so there is a radical vector v with ℓ(v)=1. Consequently s(x+tv)=s(x)+t.",
    "compute": "Choose a basis ending in v. In these coordinates s=t+q(x₁,…,xₙ), so the shear t↦t−q sends s to t. Descend the resulting cylinder isomorphism modulo (w) and (t) to obtain the required ℂ-algebra isomorphism. Target a standalone conditional theorem, not answer_P."
  }
}
