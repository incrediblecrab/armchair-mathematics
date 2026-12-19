{
  "action": "deepen",
  "reason": "The Petersen substitution census excluded adjacent ports. A path through two adjacent ports and across two joins has length three: it forbids D at both ends, a conflict absent with nonadjacent ports. The forced-D examples make this gap worth testing.",
  "hypothesis": {
    "idea": "A mixed substitution into Petersen, leaving some vertices bare and replacing others by three-port pieces, can force D at both ends of such a path in every otherwise admissible colouring.",
    "why": "The all-bare quotient is the known obstruction. Allowing bare vertices retains its short paths; requiring one designated vertex to be expanded excludes Petersen itself without losing cases, by vertex transitivity.",
    "compute": "Use every connected vertex deletion from simple cubic bases through order 16, plus deletions from the two reported forced-D controls, in every port order. Record simultaneous port colours and capped distances to C and D for each piece colouring. Test compatibility along every quotient path of one to three joins, using actual internal port distances and distance zero through bare vertices. Search by increasing number of expansions; use each successful profile assignment to discard all substitutions that realize it with at least the same clearances and internal distances. For any failure, output the expanded edge list and independently certify UNSAT from its full-graph distances."
  }
}
