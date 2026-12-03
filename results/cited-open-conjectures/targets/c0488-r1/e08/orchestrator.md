{
  "action": "deepen",
  "reason": "At (d,m,r)=(3,5,12), the grid attains 117 points. Any excess contains a 118-point subset, so one exact linkage calculation tests the first possible failure without assuming the base locus has exactly 118 points.",
  "hypothesis": {
    "idea": "No quotient of an Artinian complete intersection of five cubics has a residual Hilbert vector a with sum 125 and tail sum from degree 7 at least 7.",
    "why": "The complete intersection has length 243 and socle degree 10. For a 118-point subset Z, linkage gives sum(a)=243−118=125 and dim I(Z)₃=5+Σ_{i≥7}aᵢ. The twelve independent cubics force the tail inequality.",
    "compute": "Enumerate this slice and test both a and its link. Beyond the product tests, filter each quotient A by powers of a linear form ℓ: the layers ℓʲA/ℓʲ⁺¹A, shifted back by j, are nested quotients in four variables containing a cubic regular sequence. Apply the audited four-variable constraints to these layers without assuming maximal multiplication rank. As a positive control, retain the 117-point grid link with polynomial P⁴+zP³+z²(1+z)P², P=1+z+z²; it has length 126 and tail 7. A surviving length-125 vector is a construction target, not a counterexample."
  }
}
