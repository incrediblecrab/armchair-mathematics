{
  "action": "team",
  "reason": "The evidence favors the bound, but three gaps admit independent tests without TomLib: sporadic stabilizers with unknown fusion, the unfinished PSL₅(2) scan, and unitary frame actions beyond dimension 10.",
  "hypothesis": {
    "idea": "Use class matching to prioritize sporadic candidates, settle PSL₅(2) directly, and test the entire remaining PSUₙ(2) frame family using eigenvalue orders.",
    "why": "Each ambient class meeting H needs a distinct witness class in H. This bounds coverage even when fusion is unknown. For frames there is a stronger obstruction: an eigenvalue on a monomial cycle of length k has order dividing 3k, so a single incompatible eigenvalue certifies a derangement.",
    "compute": "1. For each unresolved sporadic G/H with both tables available, match H-classes to G-classes of equal order and compatible centralizer divisibility. Weight each edge by the ambient class size. The maximum matching weight U bounds coverage from above; resolve actual fusion for survivors with 325U>236|G|. 2. For PSL₅(2)=GL₅(2), enumerate maximal stabilizer representatives and identify the ambient rational canonical forms represented in each. Sum missing class sizes and report the minimum with its stabilizer. 3. For PSUₙ(2), use n/2<d<n and N=2ᵈ−(−1)ᵈ. Count elements of μ_N having full orbit length d under λ↦λ⁻² and order dividing no 3k for 1≤k≤n. Derive their disjoint block contributions in SUₙ(2), accounting for the determinant on the nonempty complement. Bound the large-n tail uniformly and check the remaining dimensions exactly. Treat every failed exclusion as unresolved, not as a counterexample."
  }
}
