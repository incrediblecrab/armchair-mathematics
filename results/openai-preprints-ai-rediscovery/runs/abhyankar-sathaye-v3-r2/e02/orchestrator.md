{
  "action": "deepen",
  "direction": "bound",
  "reason": "In dimension three, pursue the case where an ambient coordinate u restricts to a coordinate of the quotient. This gives a family of plane embeddings over ℂ[u] without any degree bound. Unlike ambient total degree, the denominator degree of a generic coordinate mate admits a concrete descent.",
  "hypothesis": {
    "idea": "Prove a chart-lifting lemma: if F is a coordinate in ℂ(u)[y,z] and every specialization F_a is a coordinate in ℂ[y,z], then F has a coordinate mate over ℂ[u].",
    "why": "Normalize a generic mate G so that the (y,z)-Jacobian J(F,G)=1. Write G=H/d with d in ℂ[u]. At a root a of d, J(F_a,H_a)=0. In a chart with first coordinate F_a, this says H_a is independent of the second coordinate, so H_a=h(F_a).",
    "compute": "Formalize the descent step first: replace G by (H−h(F))/d. This preserves the generic chart and its Jacobian, while u−a cancels from numerator and denominator. Once G is integral, J(F_a,G_a)=1 in an F_a-chart makes F_a,G_a algebraically independent. Use that independence to cancel denominators in the generic inverse expressions for y and z. Keep the plane-embedding theorem inputs explicit rather than assuming they are available in Mathlib."
  }
}
