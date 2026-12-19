{
  "action": "team",
  "reason": "The Thompson case needs only one ordinary character table. Test it in parallel with two broader searches: all three can produce exact certificates without constructing permutation representations.",
  "hypothesis": {
    "idea": "Test three candidates in parallel: (1) Th on its involutions; (2) another sporadic simple group on cosets of a maximal subgroup with a documented class fusion; (3) Sp(2m,2) on quadratic forms of either sign, starting with m = 3, 4, 5 and stabilizers O±(2m,2).",
    "why": "For Th, the single involution class makes odd centralizer order an exact derangement criterion. Stored fusions make a sporadic census inexpensive. The symplectic actions merit a separate test because every element preserves some quadratic form, but need not preserve one of the specified sign.",
    "compute": "For Th, list every odd-centralizer class and sum its reciprocal centralizer order, retaining multiplicities; use the published ATLAS table if GAP is unavailable. For each coset action, take the complement of the image of the documented stabilizer-to-group class fusion, or equivalently the zero classes of the coset permutation character. Sum 1/|C_G(g)| on those classes. For a reduced sum a/b, test 325a < 89b. Report any witness with G, stabilizer, omitted class labels and centralizer orders; otherwise give the smallest exact value tested and distinguish missing fusion data from exclusions."
  }
}
