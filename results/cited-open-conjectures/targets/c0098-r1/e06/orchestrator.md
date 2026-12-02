{
  "action": "deepen",
  "reason": "At p=23, prune by what all sections through the richest line can hold together, before enumerating the largest section. For each remaining axis size k=3,4,5, a section using exactly k nonaxial directions holds at most two off-axis points. This is especially restrictive when many sections share the 22-direction budget.",
  "hypothesis": {
    "idea": "Exact section capacities for a common axial set A can eliminate direction-budget allocations and make the unrestricted p=23 search smaller.",
    "why": "For a slope set B, an off-axis point (x,y) requires (x−A)/y ⊆ B. When |B|=|A|=k, this is equality, so the number of candidates is either zero or the order of the affine stabilizer of A. That stabilizer contains no nonidentity translation; it fixes a common center and acts freely away from it. Its order therefore divides 22 and either k or k−1, giving at most two candidates for each remaining k.",
    "compute": "For each axial orbit A, tabulate the maximum compatible off-axis population for each small slope budget d: enumerate B up to affine equivalence, retain points with (x−A)/y ⊆ B, enforce the pair-slope test and the k-point line cap. Discard allocations with E+Σd_i>22 or summed capacities below 23−k, where E counts directions outside the occupied vector planes. Apply the existing overlap screen and exact backtracking to surviving allocations. Verify any witness directly by affine determinant and normalized pair differences; report an exclusion only if every surviving allocation is exhausted."
  }
}
