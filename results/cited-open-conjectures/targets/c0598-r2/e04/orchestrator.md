{
  "action": "deepen",
  "reason": "Order 22 is the first unresolved case at k=6. The order-21 results suggest testing entrance types jointly: two mobile cops may win using several entrances even when no entrance alone suffices.",
  "hypothesis": {
    "idea": "Search for a 22-vertex counterexample around a maximum-degree guard g. For degree 8, R=G−N[g] must be connected on 13 vertices; for degree 7, it is connected on 14 vertices or has a 13-vertex component and an isolate.",
    "why": "Each entrance x adjacent to g has a restricted type A=N(x)∩R: on any induced path a-b-c-d in R, A cannot contain a and miss b,c,d, since g-x-a-b-c-d would induce P₆. With g stationary, the robber is confined to R. If two mobile cops win using a collection of entrance types without traversing edges between entrances, that strategy excludes every completion containing those types.",
    "compute": "Enumerate P₆-free residuals with a component requiring at least three cops. Generate entrance types using the path restriction, and test collections by the stationary-guard game, pruning supersets of winning collections. Complete survivors subject to the degree bound, fold exclusion and an induced C₆. For any proposed counterexample, output its edges, verify P₆ exclusion, and certify unrestricted three-cop evasion from every initial triple with passes allowed. Report a negative result only for the cases exhausted."
  }
}
