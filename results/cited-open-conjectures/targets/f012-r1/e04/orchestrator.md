{
  "action": "deepen",
  "reason": "Target degree two in the nonregular stars. An invariant divisor can have zero square even when the average of a non-invariant divisor’s square is nonzero. The Hodge index theorem on a projective refinement gives an exact way to detect the latter without assuming the original triangulation is regular.",
  "hypothesis": {
    "idea": "Every reduced closed-star ring with top degree e ≥ 2 has a nonzero stabilizer invariant in degree two. Test this by restricting averaged squares to the complete transverse fans of minimizing cofaces.",
    "why": "Let H be the box stabilizer and O one H-orbit of minimizing cofaces. For each C in O, pull the divisor restriction r_C(f) to a projective refinement of its transverse fan, choosing ample classes L_C compatibly under H. If all the numbers ∫r_C(f)L_C^{e−1} vanish but some r_C(f) is nonzero modulo linear functions, Hodge index gives Σ_C ∫r_C(f)²L_C^{e−2}<0. This sum is an H-invariant functional on f², so the H-average of f² cannot vanish.",
    "compute": "Build rational matrices for the combined restriction R=(r_C) and the scalar map B=(∫r_C(−)L_C^{e−1}) over each coface orbit. The sufficient test is rank R > rank B; in particular rank R > |O| needs no intersection computation. Start with an H-fixed minimizer, where transverse Picard rank at least two suffices and rank one is the simplex-fan case. Then test orbits with no fixed minimizer. Where the rank test fails, compute the degree-two Reynolds operator in the star ring directly: failure of the rank test is not evidence of a counterexample. Promote a local zero only if the full Definition 2.10 group sum also vanishes on positive identity support."
  }
}
