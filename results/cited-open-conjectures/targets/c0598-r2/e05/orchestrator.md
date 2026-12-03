{
  "action": "team",
  "reason": "Order 23 is the first size not excluded by the reported k=6 search. Splitting by maximum degree gives three exhaustive branches, two of which can reuse smaller residual catalogs.",
  "hypothesis": {
    "idea": "Test separately whether three cops suffice when (1) Δ=9 and the residual has order 13, (2) Δ=8 and it has order 14, or (3) Δ=7 and its component sizes are 15 or 13+2.",
    "why": "Holding a maximum-degree guard fixes the robber’s residual component. If two mobile cops can win there using the available entrances, the graph is excluded. Failure of that test is not a robber certificate.",
    "compute": "Verify catalog coverage, including newly allowed internal degrees 9 and 8. Enumerate compatible entrance types and their edge constraints before completing graphs. In the 13+2 branch, require each endpoint of the isolated edge to have an entrance missing the other. Screen completions at every guard and guard pair. For any survivor, output its adjacency list, check every six-vertex subset for an induced P₆, and compute the unrestricted three-cop evasion fixed point, including passes and repeated cop positions. Require a certified robber start for every initial triple."
  }
}
