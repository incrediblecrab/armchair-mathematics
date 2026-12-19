{
  "action": "deepen",
  "reason": "The 154 tested graphs do not exhaust order 22. A minimum counterexample satisfies a neighborhood condition that can prune the unrestricted search before any cop-game computation.",
  "hypothesis": {
    "idea": "Search at k=6 for a minimum-order counterexample in which every ordered pair u,v of distinct vertices has a third vertex w adjacent to u but not to v.",
    "why": "If no such w exists, projecting u to v preserves every move or pass, and G−u is connected and P6-free. A three-cop win on G−u lifts to G: play against the projected robber. If a cop catches the projection at v while the robber is at u, keep that cop at v. Every exit from u is covered, and a second cop can walk to u. Thus deleting u preserves any three-cop loss, contradicting minimality. This works even when u and v are nonadjacent.",
    "compute": "Add the ordered-pair witness constraints to the maximum-degree residual search. Prioritize order 22; check smaller orders with the same reduction rather than relying on the unreplayed order-21 exclusion. Record a replayable completion or exclusion for each residual branch so truncated output cannot be mistaken for exhaustion. For any survivor, exhaust induced P6 extensions and compute the unrestricted three-cop trap with passes and coincident cops. Report a counterexample only with its adjacency list and a closed trap covering every initial placement."
  }
}
