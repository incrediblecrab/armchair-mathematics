{
  "action": "deepen",
  "reason": "The order-14 family searches did not exhaust the unrestricted balanced class with (ℓ,h)=(3,10). It has the most witness slack, yet fixing two sparse blocks determines every remaining row and column sum.",
  "hypothesis": {
    "idea": "Test whether a 7-by-7 high–high forest with ten edges admits jointly compatible witnesses for all ten edges, without assuming symmetry or a path shape.",
    "why": "The three low–low entries form a matching: otherwise at most two vertices cover all arcs in that direction between the degree classes. Each mixed block therefore has 7·4−3=25 entries. On each high side the degree sum is 25+10=35, forcing all seven degrees to equal five.",
    "compute": "Fix the low–low matching and enumerate high–high forests up to bipartition-preserving isomorphism, including isolates. For each forest edge choose a rectangle with |A|+|B|=12 containing that edge and no other fixed entry. Impose its required zeros in both mixed blocks; prune a branch whenever either block fails its exact row/column-sum flow test. For surviving branches, search all completions with a perfect matching in each mixed block and no nonempty-sided zero rectangle of size sum 12. Contract the mixed matchings. Report a candidate only with its arc list, degree pairs, all 106 vertex-deletion checks, and a separating cut for every single-arc deletion; otherwise report exhaustive rejection counts for this tuple."
  }
}
