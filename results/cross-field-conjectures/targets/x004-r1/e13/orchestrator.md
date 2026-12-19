{
  "action": "deepen",
  "reason": "At m=12, disconnected cuts are the only remaining possibility for a ten-move cycle. All 80 sampled cases failed on unchanged allocations or opposite gains, before best-response comparisons were needed. An exhaustive test can exploit those cheap filters.",
  "hypothesis": {
    "idea": "No disconnected ten-move loop at m=12 admits strictly profitable adjacent best responses for both agents, even from arbitrary entry reports.",
    "why": "Every used cut must occur at least twice: only a swap at cut k changes the set of items in the first k positions, and that set must return to its initial value. Thus ten moves use at most five distinct (agent, cut) pairs. This bounds the cut patterns without assuming that gaps between cuts or unmoved items are irrelevant.",
    "compute": "Enumerate closed cut words for the 2+8 and 4+6 splits, both mover assignments, and every disconnected embedding in the 11 cut positions. Deduplicate cyclic rotations but preserve move order. Fix agent 1’s entry ranking to identity by relabeling. For each word, use a permutation constraint for agent 2’s entry ranking and exact RR pick traces to filter unchanged allocations and opposite full-bundle gains. For each survivor, impose one common utility vector per mover: gain over stay at least 1 after scaling, and weak superiority to every other adjacent cut. Search backward for a prefix whose starting reports are truthful under those same utilities. Certify a hit by replaying every menu with rational utilities through the repeated labeled profile. If enumeration is incomplete, report the exact coverage rather than excluding the period."
  }
}
