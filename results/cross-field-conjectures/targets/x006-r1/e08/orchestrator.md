{
  "action": "deepen",
  "reason": "The all-length certificate at ratio 3/2 can be tested symbolically: for any finite set of reference words, only finitely many ratio breakpoints affect fairness or dominance. This can test arbitrarily large, independently chosen row ratios without imposing an item cutoff.",
  "hypothesis": {
    "idea": "For three agents, exact TPROP1 always exists when row i has magnitudes in {0,1,h_i}, for arbitrary independent h_i>1.",
    "why": "For a fixed abstract word and recipient history, each row deficit is A+B·h_i and its repair is 0, 1, or h_i. Thus every prefix-fairness and state-dominance comparison depends on at most one ratio and changes truth only at a rational breakpoint.",
    "compute": "Replay the 201 reference frontiers on the 53 common-sign abstract columns, retaining the underlying words rather than just the states that survived at 3/2. Partition ratio space on demand at exact comparison roots; test breakpoint singletons as well as open intervals and unbounded tails. Where an edge loses coverage, first seek another covered reference, then expand the frontier search in that cell, refining it when longer words introduce new roots. A closed nonempty reference system certifies every length in its cell. A lost edge alone proves nothing: promote only a word with an empty exact fair frontier, instantiated at rational ratios and independently verified by the disjoint-mask partition test."
  }
}
