{
  "action": "deepen",
  "reason": "The 44-point mixed residual target has a geometric constraint the numerical sieve did not use: its six Artinian quadrics should contain a product of two linear forms. This reduces the target to a four-variable calculation without assuming EGH.",
  "hypothesis": {
    "idea": "Rule out the residual Hilbert vector g=(1,5,9,10,11,6,2) by analyzing the common locus of its six quadrics in P⁴.",
    "why": "Four regular quadrics could be completed by a cubic, giving g₆≤1, whereas g₆=2. The quadrics therefore vanish on an integral curve C. If C spans Pˢ with s<4, products having one factor vanishing on C form a family of dimension 7−s. Since H_C(2)≥2s+1, this family meets the P⁵ of residual quadrics inside P(I_C(2)). If C spans P⁴, the extremal bound of six quadrics forces C to be a rational normal quartic. Its coordinate ring has dimensions 13 and 17 in degrees three and four. Reaching g₃=10 kills three independent binary forms of degree 12; their products with binary quartics span at least seven dimensions, forcing g₄≤10 instead of 11.",
    "compute": "Verify the curve argument in arbitrary characteristic. For the forced product ℓm, enumerate the quotient by ℓ and the colon by ℓ, then reverse the factors; include ℓ=m. Both sides have at most four variables and inherit a base-point-free cubic system. Apply the audited four-variable linkage and nesting constraints to the exact identity gᵢ=bᵢ+cᵢ₋₁. If no split survives, this excludes the proposed 118-point Hilbert vector, not the entire (3,5,12) slice."
  }
}
