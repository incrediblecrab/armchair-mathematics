{
  "action": "deepen",
  "reason": "The exact counts at n=11,13,17 already force witnesses with a previously untested symmetry. Testing that symmetry at the four open F₄ lengths needs at most 3¹⁴ candidates per length and does not assume a padding identity.",
  "hypothesis": {
    "idea": "For n=2m+1 in {21,25,27,29}, seek cyclic weights (a₁,…,aₘ,āₘ,…,ā₁,1) with Q=zⁿ, where ā=a² in F₄.",
    "why": "On normalized solutions, Frobenius and reflection fixing the last edge are commuting involutions. Neither alone fixes a solution: Frobenius would force all weights to be 1, and reflection would pair all weights except the final 1. Either way Σcᵢ=1, contradicting the vanishing zⁿ⁻² coefficient. Since the known counts 154, 286, 1870 are all 2 modulo 4, some orbit at each length has size two and is fixed by the combined involution. That gives exactly the proposed word form.",
    "compute": "Enumerate the m nonzero half-word entries, retaining only an odd number of nonunit entries so that Σcᵢ=0. Test Q=zⁿ by the exact matching recurrence; reflection makes every coefficient Frobenius-fixed, leaving only binary coefficient conditions. For each hit, reconstruct the increments and certify cyclic closure and nonbacktracking directly by (1) at k=2n−4. A zero count excludes only this symmetry class, not the conjecture."
  }
}
