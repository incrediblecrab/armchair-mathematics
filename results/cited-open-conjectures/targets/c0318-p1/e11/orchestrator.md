{
  "action": "deepen",
  "reason": "At n=15, orbit 9598 rules out a certificate using only singletons and pairs, but not one using triples. Absorbing it into an already-tight pair takes only 37 rotation-reduced clique tests per candidate and leaves the rest of the partition intact.",
  "hypothesis": {
    "idea": "The 15-gon has an unrestricted upper certificate of size 208,012: form tight pairs, then absorb uncovered defective orbits into selected pairs to make tight triples.",
    "why": "Let A be orbit 9598. Its exhibited seven-clique realizes every nonconsecutive rotation difference, while consecutive rotations are disjoint. Thus cliques in A are exactly the independent sets of the 15-cycle. If B∪C is tight, a clique exceeding 4+q_B+q_C must use at least five members of A. Up to rotation there are only 26, 10, and 1 choices of those members at sizes five, six, and seven, respectively.",
    "compute": "Prioritize tight pairs B,C for which the recorded excess of A∪B is at most q_C and that of A∪C is at most q_B. For each of the 37 choices K, restrict B∪C to masks meeting every member of K. The triple is tight exactly when each restricted clique number is at most 4+q_B+q_C−|K|. Reserve a passing triple, match remaining defective orbits into tight pairs, and try the same absorption test for leftovers. Accept an upper bound only with a replayable partition covering all 49,536 orbits exactly once and verified block bounds summing to 208,012; a failed absorption is not a counterexample."
  }
}
