{
  "action": "deepen",
  "reason": "Test the 17-site profile (4⁷,3¹⁰) without relying on full pairs. A code weight-enumerator test can exclude every placement at once, and its smallest version needs only 5,985 composition types before symmetry reduction.",
  "hypothesis": {
    "idea": "Every placement of these 17 sites in C₅⁷ has a 5-sum or a 30-sum. At length 58 the reserve argument turns the former into the latter.",
    "why": "Let C be the kernel over F₅ of the matrix with columns (1,gᵢ). A word w represents a forbidden selection exactly when its least residues fit the site capacities and sum to 5 or 30 as integers. We may assume matrix rank eight: if it is smaller, extend its row space to dimension eight, which only shrinks the kernel and preserves any avoider. The dual then contains the all-ones word, so its composition counts are invariant under all symbol maps x↦ax+b with a≠0.",
    "compute": "First use the ordinary complete weight enumerator: impose MacWilliams identities, nonnegative counts, the code sizes 5⁹ and 5⁸, and zero primal counts for every composition with no digit 4 and residue sum 5 or 30. If feasible, distinguish m designated full sites from the rest using the two-block complete weight enumerator; allow digit 4 only in that block, increasing m up to seven. Verify any LP infeasibility with an exact rational dual certificate. A feasible enumerator is not a witness: for any realized matrix compute the indexed N₃₀ exactly by summing ∏ᵢ binom(cᵢ,wᵢ) over capacity-fitting kernel words of residue sum 30."
  }
}
