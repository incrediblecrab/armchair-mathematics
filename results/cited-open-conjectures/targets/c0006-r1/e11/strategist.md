[
  {
    "idea": "Upward at (4,9): order the 28 edge copies of a seven-vertex multigraph, colouring two copies blue if they share an endpoint and red otherwise.",
    "why": "Four red-clique vertices would require eight distinct endpoints, but only seven are available. The order therefore only has to prevent non-clique red MC₄s while avoiding blue AP₉. This builds a new host from incidences rather than expanding the logged 24-vertex witness.",
    "compute": "Take three copies of the cycle (1,2,3,4,5,6,7) and one copy of either (1,3,2,4,5,6,7) or (1,4,3,2,5,6,7). Each host has nine distinct edge types. Keep parallel copies consecutive on a circle and enumerate the 8! oriented cyclic packet orders per host. Reject red MC₄s on the nine types: a red cycle cannot use two copies from one packet. For each survivor test all 28 linear cuts, including cuts inside packets, for the longest blue outside-in alternating path.",
    "progress_signal": "A surviving order with longest blue AP at most 8 refutes the conjecture. Publish its edge-copy order and independently count both forbidden patterns on increasing subsets. If none survives, the minimum blue path maximum over red-valid orders measures exactly how far these two hosts miss."
  },
  {
    "idea": "Downward at (3,12): test whether the conjectured 27-vertex avoider is impossible by rooting the search at a forced blue clique of size 11.",
    "why": "The logged blue-edge bound gives at most 215 blue edges, hence at least 136 red edges. Maximum red degree 10 would allow only 135. Since every red neighbourhood is a blue clique, maximum red degree is exactly 11. Thus the root and its 11 neighbours are mandatory, not a template assumption.",
    "compute": "Use a rooted SAT instance with the 11 neighbours in relative order, leaving their interleaving with the root and the other 15 vertices free. For each outsider x, form the AP₁₂ traversal on the clique plus x: at least one traversal edge incident to x must be red. Two outsiders sharing a red clique neighbour must be blue-adjacent. Impose full triangle and ordered AP₁₂ avoidance as well. Require every blue pair to have a common red neighbour: any avoider can be saturated by adding red edges until this holds.",
    "progress_signal": "A checked UNSAT proof covering every root position gives R(3,12) ≤ 27, strictly below 28. A verified 27-vertex model instead establishes the conjectured lower bound at this parameter; it is not a counterexample."
  },
  {
    "idea": "Upward at (9,4): look for a 26-vertex colouring whose red cycle lengths skip 9 but include 10.",
    "why": "A red monotone decagon forces every chord skipping one decagon vertex to be blue: a red chord would close the other nine. This core is feasible in isolation. Colouring exactly those ten chords blue on the decagon avoids both patterns: a non-wrap blue chord has no shorter blue successor from its low endpoint, and a wrap chord has no earlier blue predecessor at its high endpoint.",
    "compute": "Use ten anchor indicators on the 26 cyclic positions. First require one or two nonanchors in each anchor gap, so exactly six gaps have two. Force consecutive anchor pairs red and skip-one pairs blue; leave every other edge free. Keep the linear cut fixed and let the indicators range over all placements. Forbid blue ad,db,bc for every a<b<c<d, and forbid a red increasing path of exactly eight edges with a red closing edge. A second run can drop the gap-size condition without changing the decagon constraints.",
    "progress_signal": "A model with zero red MC₉ and zero blue AP₄ on direct subset enumeration refutes the value 26. Checked UNSAT after dropping the gap condition would instead rule out every 26-vertex counterexample containing a red monotone decagon, without ruling out other colourings."
  }
]
