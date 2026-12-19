{
  "action": "deepen",
  "reason": "The A7 parity dip disappeared because the conditional half-slices were proportional. Test asymmetric halves where that explanation does not apply. Ptolemy lets us recombine half-slices exactly without expanding each cluster monomial from scratch.",
  "hypothesis": {
    "idea": "Cut along z=p_uv and take two noncrossing arcs p_ik and p_i'k' crossing z, with distinct endpoints on each side and positive powers r,s. Look for an off-axis choice where the full slice is a sum of exactly two contributions with separated modes.",
    "why": "In p_ik=(p_ui p_vk+p_iv p_uk)/z, call the first summand a first choice. On an even-sided half, alternating vertex weights +1,-1 give each diagonal the sum of its endpoint weights. Boundary edges and z have weight zero, while a first choice changes the left weight by two in absolute value. Thus fixed left exponents determine the total number H of first choices. At H=1 there are exactly two states, with multiplicities r and s; no omitted states can fill a putative valley.",
    "compute": "Enumerate triangulated hexagon–hexagon (A7) and hexagon–octagon (A9) halves independently, initially with 1≤r,s≤8. For each off-axis exponent vector with H=1, retain the two coefficient polynomials in z, keeping z as a boundary variable. Pair records in noncrossing endpoint order. Test the exact slice z^(-r-s)(r L10 R10+s L01 R01), prioritizing pairs whose product modes separate. Check every adjacent triple and verify any negative determinant by direct Ptolemy expansion in the glued seed. If H=1 passes, reuse the records method at H=2 with all feasible states and their binomial weights."
  }
}
