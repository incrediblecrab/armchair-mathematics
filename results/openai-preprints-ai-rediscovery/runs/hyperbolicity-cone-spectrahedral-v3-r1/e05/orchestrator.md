{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test the full Vámos polynomial one order beyond contraction. At a positive point supported on a four-element circuit-hyperplane, contraction records the supporting half-space; the second-order boundary also sees bases meeting that hyperplane in only two elements.",
  "hypothesis": {
    "idea": "The curvature along this face may rule out pencils of every size. Let f be positive on the circuit-hyperplane H and zero elsewhere, and let y be supported off H with coordinate sum zero. The threshold for f+s y+s²t1 to second order is R(f,y) = −[s²]p(f+s y)/D₁p(f).",
    "why": "For a normalized representing pencil L, U = ker L(f) is independent of f by positivity of the coefficients. Smoothness and tangency force the U-by-U block of L(y) to vanish. Taking the Schur complement then forces R(f,y) = λmax(V(y)ᵀ B(f)⁻¹ V(y)), where B(f) is L(f) restricted to U⊥ and V(y) is the U⊥-by-U block of L(y). The same B and V must work for every f and y, even when U has dimension greater than one.",
    "compute": "First prove the Schur-limit identity with arbitrary kernel multiplicity. For each inequivalent H, expand the numerator as a quadratic form in y; the denominator is 4e₃(f). Compare the residues as f approaches lower-dimensional faces, looking for incompatible constraints on the same V. An obstruction must exclude arbitrary block sizes, not just a scalar Schur complement or the known size-176 pencil."
  }
}
