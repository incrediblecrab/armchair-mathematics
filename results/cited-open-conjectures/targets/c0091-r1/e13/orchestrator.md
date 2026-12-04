{
  "action": "deepen",
  "reason": "The last census has an exact boundary: a 17-vertex shore B with five marks M belongs to the tested family if and only if B−M has a perfect matching. Removing that matching leaves the spanning cycles, and conversely. This lets us keep the restrictive subdivided K4 shore S and search only genuinely untested joins.",
  "hypothesis": {
    "idea": "A 17-vertex shore B with no perfect matching on its twelve unmarked vertices may admit a colouring jointly with S but exclude every four-colouring of the join.",
    "why": "Tutte’s theorem gives a small exhaustive split. For U = V(B)−M, failure of a perfect matching is equivalent to some X ⊆ U for which U−X partitions into exactly |X|+2 odd blocks with no edges between blocks. Even components can be absorbed into an odd block, and surplus odd components merged in pairs. Thus |X| ≤ 5, and block sizes can be fixed up to permutation before choosing edges.",
    "compute": "For each block-size pattern, fix five labelled marks and their spokes to S. Synthesize a simple connected cubic join together with a proper 2-homogeneous colouring on up to 26 colours, so unrestricted-impossible candidates never enter the four-colour test. For each four-colouring found, require future candidates to invalidate it at some vertex, either on an incident edge or in its open neighbourhood. On a four-UNSAT candidate, return the edge list, explicit unrestricted colouring and independently checkable four-UNSAT certificate. Exhaustion would exclude every remaining 17-vertex shore against S, not the general question."
  }
}
