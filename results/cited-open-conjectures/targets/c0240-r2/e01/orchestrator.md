{
  "action": "swarm",
  "reason": "Search the general conjecture first. The complement formulation gives both an exact clique test and a non-interval equality case from which to look for a strict improvement.",
  "hypothesis": {
    "idea": "Search for a family of omission sets larger than the obvious power set. Write C = Z_n \\ B and X = Z_n \\ S. Two members are compatible exactly when X ∪ Y lies in a single translate of C. The target is therefore more than 2^|C| omission sets, not merely a nonstandard family attaining equality.",
    "why": "For n = 7 and C = {0,1,3}, every pair of points lies in a translate of C because C − C = Z_7. The empty set and seven singletons thus attain 2^3 = 8 without sharing a common translate. This gives a concrete seed for perturbation and a check on the search.",
    "compute": "In parallel, run exact clique searches for small n up to affine equivalence; test difference-cover constructions extending the seven-point seed; and test nonuniform families mixing singleton and larger omissions. For the clique search, group each eligible X by its support T(X) = {t : X ⊆ C+t}, weighting each support by its multiplicity. Distinct supports are adjacent exactly when they intersect. Expand any clique of weight greater than 2^|C| and independently verify every pairwise union against the translate list."
  }
}
