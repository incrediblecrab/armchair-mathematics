{
  "action": "deepen",
  "reason": "A spanning PG(3,q) core is the first untested case where point–line–plane flags matter. Averaging over ambient planes reduces the search to eight local profiles per parameter tuple, while q=2 allows an exhaustive check on actual restrictions.",
  "hypothesis": {
    "idea": "Test whether varying the plane sections of a spanning set K in PG(3,q) can destroy real-rootedness in the shared-core construction.",
    "why": "For each ambient plane P, let b indicate whether K∩P spans P, and let (p,L,I) count its points, secants and point–secant incidences. For T=∅,{1},{2},{1,2}, put a_T=1,p,L,I respectively. The core flag count f(T) is the sum of a_T over planes divided by the number of planes through a fixed flat of rank max(T), taking max(∅)=0. The count f(T∪{3}) is the sum of b·a_T, and appending rank 4 changes no count because K spans. Thus Γ is an average of local polynomial contributions. For b=1 the four plane-histogram corners suffice; for b=0 the four endpoints are the empty set, a singleton, two collinear points and a full line.",
    "compute": "Start with q=2: enumerate the spanning subsets of the 15 points, deduplicate their exact flag vectors, and Sturm-test Γ for unequal two- and three-branch patterns at ranks 9–17. Then test the eight virtual profiles for common rational separators at q=3,4,5,8 and the same ranks. If separation fails, target realizable K with the offending plane-section statistics; a virtual profile is not a witness. For any actual hit, report K, q and the branch dimensions, recompute H* by reduced-kernel inversion, and certify nonreal zeros by a whole-line Sturm count below the square-free degree."
  }
}
