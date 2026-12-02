{
  "action": "team",
  "reason": "A counterexample must force imbalance at least four, not merely rule out a bisection. It suffices to search connected graphs: if each component admits imbalance zero or two, swapping colors on components lets their imbalances sum to zero or two in absolute value.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small connected cubic obstruction; a tree of blocks whose bridges force their imbalances to reinforce; and a bridgeless obstruction formed by joining Petersen-derived blocks across two- or three-edge cuts.",
    "why": "Small-graph enumeration avoids structural assumptions. The two block searches target larger graphs where local colorings exist but their near-balanced combinations might be incompatible across a cut.",
    "compute": "Enumerate small connected cubic graphs by increasing order. For the block searches, tabulate every attainable signed imbalance by terminal colors and each terminal's number of same-colored internal neighbors; compose tables, rejecting joins that give any vertex two same-colored neighbors. Independently check each candidate with a Boolean variable per vertex: forbid both monochromatic assignments on every three-vertex path. Compute all attainable black-class sizes. An explicit edge list with an exact size set disjoint from {n/2-1,n/2,n/2+1} is the target."
  }
}
