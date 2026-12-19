{
  "action": "deepen",
  "reason": "Affine G₂ has bases where every cover misses positivity, but the stabilized search covered only three coatom families on one ray. At fixed corank, an exact search can test every affine G₂ top without assuming a translation cutoff.",
  "hypothesis": {
    "idea": "A nonspherical affine G₂ top outside the tested ray may retain a positive vertex two edges above a clean base while losing all of the base’s positive reflection neighbors.",
    "why": "The two-edge test is exhaustive: choose a maximal failing base x below a fixed top w. A cover y on a chain from x to a positive vertex has zero defect. Since y cannot itself be a failing base, it has a positive upward reflection neighbor z.",
    "compute": "Take J empty. Search coranks h=5 through 8 first, then 9 and 10. Write each element as t_λv with λ in the coroot lattice and v in the finite G₂ Weyl group. For fixed finite parts, affine reflection incidence and the length formula are Presburger-definable; Bruhat comparison at rank gap i is a chain of i reflection covers. Build the positive-defect relation at each gap i by requiring at least i+1 distinct upward reflection neighbors below w. Test for x with no defect and no positive upward neighbor, but with x covered by y and y→z positive. For any solution, independently enumerate [e,w] from a reduced word and list every upward neighbor of x with its degree. Report an exhausted corank only if the exact query returns empty."
  }
}
