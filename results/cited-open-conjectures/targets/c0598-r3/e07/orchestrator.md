{
  "action": "deepen",
  "reason": "A robber who can evade three mobile cops must survive a change of guard vertex, not merely defeat each parked guard separately. This gives a sound pruning test for the unfinished order-23 search.",
  "hypothesis": {
    "idea": "Switching one designated cop between adjacent guard vertices eliminates order-23 branches that survive stationary-guard tests.",
    "why": "Let K_v contain the robber positions still possible when the guard is at v and it is the cops’ turn. If the guard moves to w while the other cops pass, every surviving r in K_v needs a reply in N[r] intersecting K_w. If the guard stays, the robber must remain in one component of G[K_v]; two roaming cops can eliminate that component if they can capture a robber confined to it.",
    "compute": "Initialize K_v outside N[v]. Alternate the switch and component deletions to a fixed point. On partial graphs, allow the robber every undecided edge but use only forced edges for cop moves and capture; an empty K_v then excludes every connected completion. Replay the 16 reported order-22 neighborhood multisets as a check, then apply the test at order 23 without assuming the exterior is connected. For any survivor, run the unrestricted three-cop game and save the adjacency masks, exhaustive P6 check, and placement-covering evasion relation before claiming a counterexample."
  }
}
