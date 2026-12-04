{
  "action": "deepen",
  "direction": "bound",
  "reason": "Use a consequence of the cylinder isomorphism not captured by the gradient test: after spreading out, every fiber of the slice has the same finite-field point count. This can detect an obstruction on a single exceptional hyperplane even when the slice has arbitrarily high degree.",
  "hypothesis": {
    "idea": "Prove cancellation when the slice is s = x^d y + F(x,z), with d ≥ 1, z a nonempty tuple, and g(z) = F(0,z) of degree at most two. Impose no degree bound on F away from x = 0.",
    "why": "Spread R ≅ (R/(s))[w], with w corresponding to s, to a finitely generated coefficient ring. Over an odd finite residue field, all s-fibers have equal size. Counting separately at x = 0 and x ≠ 0 forces all g-fibers to have equal size. For a quadratic g this forces its linear part to be nonzero on the radical of its polar form: otherwise every radical shift preserves g, while each nonradical shift gives equality on exactly one affine hyperplane, yielding strictly more collisions than equal fibers permit.",
    "compute": "Formalize the collision count first. To transfer the obstruction, if the complex linear part annihilates the radical, include a witness that it lies in the polar matrix's image in the coefficient ring before taking an odd finite residue field. The resulting contradiction gives a constant direction with derivative one, so a coordinate change makes g = z₁. Over the other variables, substitution z₁ ↦ F is then the identity modulo x and hence invertible modulo x^d. Lift its inverse Q and use (z₁ − Q(s))/x^d as the companion coordinate; verify the inverse explicitly and descend the cylinder isomorphism."
  }
}
