{
  "action": "deepen",
  "reason": "Pursue a positive result in arbitrary degree: a hyperbolic polynomial with a completely split interlacer should have an explicit symmetric pencil. Interlacing would certify that the extra determinant factors make no extra cut. This does not assume every hyperbolic polynomial has such an interlacer.",
  "direction": "P",
  "hypothesis": {
    "idea": "Let pₓ(t) be the monic normalization of the line polynomial. Suppose qₓ(t)=∏ⱼ(t−ℓⱼ(x)) interlaces pₓ for every x, with each ℓⱼ a real linear form. Prove that pₓ/qₓ=t−ℓ₀(x)−∑ᵢ Qᵢ(x)/(t−ℓᵢ(x)), indexed by distinct forms, where every Qᵢ is a positive semidefinite quadratic form.",
    "why": "Away from collisions, interlacing makes all negative residues Qᵢ nonnegative. Their sum is the quadratic polynomial read from the 1/t coefficient at infinity, so each residue is locally bounded even near collisions. Its only possible denominator factors are real linear forms ℓᵢ−ℓⱼ. Boundedness across a generic point of each such hyperplane forces cancellation with full multiplicity.",
    "compute": "In Lean, first cancel the forced common powers from identical interlacer forms, then prove the bounded-residue cancellation lemma. Write each Qᵢ as a sum of squares of linear forms and use those forms as the off-diagonal entries of a symmetric arrowhead pencil with diagonal blocks ℓᵢ(x)I. Pad each block to at least the multiplicity of ℓᵢ in qₓ. Prove its characteristic polynomial is pₓ times only interlacer factors; since their roots lie between the extreme roots of pₓ, positive semidefiniteness is exactly membership in the original cone."
  }
}
