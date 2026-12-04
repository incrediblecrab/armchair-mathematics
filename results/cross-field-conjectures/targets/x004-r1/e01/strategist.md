[
  {
    "idea": "A five-item cycle may require unequal utility gaps or a tie between distinct best responses. This case is small enough to settle for all additive utilities.",
    "why": "Agent 2 receives a pair, and agent 1 receives its complement, so each agent's bundle comparisons reduce to pair-sum comparisons. For four items ranked a>b>c>d, the only undetermined comparison is v(a)+v(d) versus v(b)+v(c). With five items there are just five such comparisons per agent.",
    "compute": "Enumerate the 3^5 sign patterns, including equality. Keep one exact rational utility vector per feasible pattern: set the bottom value to zero and, by scaling, require every strict inequality to have margin at least one. Fix agent 1's ranking to 12345, enumerate all 120 rankings for agent 2, and cross the feasible utility types independently. From each truthful profile, run DFS over both movers and every tied, strictly profitable adjacent best response.",
    "progress_signal": "An edge to a DFS ancestor gives the truthful prefix and cycle. Export both utility vectors and, at every step, the mover's payoff for staying and for each adjacent swap. If every search finishes without such an edge, m=5 is excluded exactly, including ties."
  },
  {
    "idea": "Extra items interleaved into Proposition 3.11's rankings may turn its nonadjacent b,d exchange into several profitable adjacent moves.",
    "why": "The missing part of the published cycle is agent 2's change from bcd to dcb across c. Appending bottom-ranked items leaves the original picks unchanged. An item inserted earlier can change who takes c during an intermediate report, so the intermediate swap need not be payoff-neutral.",
    "compute": "Insert two or three new items anywhere in the truthful orders dbac and bcda, preserving the four original items' order. Up to renaming the new items this gives 450 and 7,350 ranking pairs. For each agent independently, try rank gaps of one except immediately below a new item, where the gap is H in {1,4}. Search the reachable best-response graph using full rankings, allowing either agent to move between the steps of the projected exchange.",
    "progress_signal": "Look for a legal path where agent 2's projection on b,c,d reaches dcb and agent 1 subsequently reverses b,d. That identifies a working part of the construction; only a return to the same full bid vector, with every prefix and cycle move checked against all alternatives, counts."
  },
  {
    "idea": "A longer cycle may arise when an item that was safe to postpone becomes contested several rounds later, making it profitable to undo an earlier agreement between the reports.",
    "why": "Every adjacent swap changes the Kendall distance between the reports by exactly one, so every cycle needs a distance-increasing edge. Theorem 3.12 rules out item-preserving moves for that edge. Staggering when each opponent wants an item directly tests whether a previously safe demotion can become a profitable sacrifice.",
    "compute": "Use k=6,7 pairs of items. In agent 1's order keep a1,...,ak in order and insert b_j after a_min(k,j+d_j). In agent 2's order keep b1,...,bk in order and insert a_j after b_min(k,j-1+e_j), with index zero meaning before b1. Order insertions in the same gap by increasing j. Let d and e independently repeat any length-three word over {0,1,2}: 729 instances per k, all with truthful pick trace a1,b1,...,ak,bk. Use integer Borda utilities and explore all tied best moves from truth, prioritizing but not requiring distance increases.",
    "progress_signal": "Record the first reachable distance increase and which demoted item the opponent takes. It defeats the distance potential, not the conjecture. A DFS ancestor return supplies the candidate certificate; absence of any increase in a fully explored family proves that family acyclic."
  }
]
