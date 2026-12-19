{
  "action": "team",
  "reason": "Reduce the search to one parity. For the transposition class T, it suffices to find C in A_n of size (n−2)! such that no difference cd⁻¹ of distinct members is a 3-cycle or a double transposition. Those are exactly the nonidentity products of two transpositions, so the sets Tc are disjoint and exhaust the odd permutations by counting.",
  "hypothesis": {
    "idea": "Test three routes in parallel: character-based divisibility obstructions, unrestricted exact cover at the smallest surviving n, and symmetry-reduced exact cover using unions of subgroup orbits.",
    "why": "The transposition class sum acts on each irreducible representation by its content sum. Nonzero content sums force Fourier components of a tiling indicator to vanish, giving exact counting constraints that can rule out degrees before search. Orbit reduction can reach larger degrees, while unrestricted search avoids assuming a tile has symmetry.",
    "compute": "For n≥4 in increasing order, derive and apply the divisibility constraints, then search surviving degrees for C. For any candidate, give C explicitly, fix s=(1 2), set Y=C∪Cs, and compute the multiplicity histogram of ty over T×Y using left-to-right products. The required certificate is exactly n! distinct permutations, each with multiplicity one."
  }
}
