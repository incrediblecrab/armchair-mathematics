{
  "action": "deepen",
  "reason": "At d=41 all five tested densities share exact root separators, so the shrinking ratio alone is weak evidence of a collision. Three binary forms give a sharper test: two cuts of exactly the same density can have different affine geometry.",
  "hypothesis": {
    "idea": "The affine shape of the retained part of fiber 6, rather than its density alone, can move the two nearest-to-zero Γ-roots toward collision.",
    "why": "In F₂³ a four-point mask can be a plane {0,1,2,3} or a tetrahedron {0,1,2,4}. The plane reproduces the tested half-density control; the tetrahedron is new. Since 6 is outside span(T), a linear shear can translate the mask while fixing every thin point. Thus only ten affine mask classes need testing across all densities.",
    "compute": "Keep S, T and the zero thin offsets fixed. At d=28 and 41 retain (w,6) exactly when the values of three independent forms on w lie in the mask. Compute Γ by K⁻¹V in the seven-bit quotient for all ten classes. Match the deletion, quarter, planar-half and full controls exactly. Isolate a₁ and a₂ separately with rational brackets and compare the two half-density masks at fixed d. If a known separator fails, count roots by square-free Sturm; report a counterexample only after independent flag recomputation confirms fewer distinct negative Γ-roots than the square-free degree, with Γ(0)>0."
  }
}
