{
  "action": "extremes",
  "reason": "The vanishing gap for two bridged cliques makes their perturbations worth testing. Use exceptional vertices with different, overlapping neighborhoods in both cliques: this lets bridge placement vary without forcing all ports on a side to have the same neighbors.",
  "hypothesis": {
    "idea": "Start with two disjoint cliques and add two vertices x,y. In each clique, prescribe four multiplicities for vertices adjacent to neither, only x, only y, or both. Allow xy to be present or absent and retain connected graphs.",
    "why": "The overlap is a useful independent parameter: holding the two attachment counts fixed on each side preserves the degrees of x and y, but changes the clique degree classes and can affect R and λ₂ differently. Exact spectral computation stays small: deleting x,y leaves A+I of rank two, so A+I has rank at most six at every scale.",
    "compute": "Enumerate all profiles for clique sizes up to 8, including unequal sizes, modulo the two swap symmetries. Then test large nearly equal cliques with attachment counts and overlaps near both endpoints and in the interior. Form the equitable quotient on nonempty classes and the two singletons; omitted eigenvalues are −1. Screen for m<λ₁(λ₂+1). For each survivor, compare the degree-class edge sum with 1+λ₂ using rational radical bounds and Sturm isolation. Report a counterexample only with its eight multiplicities, xy flag, and strict disjoint bounds."
  }
}
