{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (Reed [16], unnumbered): “In 1996, Reed [16] conjectured that γ(G) ≤ ⌈n/3⌉ for every connected cubic graph of order n.”",
  "reason": "The extraction respects §1’s conventions “All graphs are finite and simple unless explicitly called multigraphs” and “A graph is cubic if every vertex has degree three,” and the Abstract’s domination condition “every vertex outside S has a neighbor in S.” The edge list gives a connected simple cubic graph: six 17-vertex lobes attached by bridges to a four-vertex claw, for 106 vertices and 159 edges. In block 10–17, the only pairs dominating 10–15 are {11,15} and {12,15}; either pair leaves 16 and 17 needing 4 and 25 respectively, so the lobe root 4 must be selected and the opposite block containing 25 cannot itself use just two vertices. Each lobe therefore needs at least six selections, and dominating 0 requires another in {0,1,2,3}, giving 37 > ⌈106/3⌉ = 36. The disproof is known: §1 states, “In the general case, Kostochka and Stodolsky [11] disproved the conjecture by constructing a sequence of connected cubic graphs whose domination ratios γ(G)/n converge to a value of at least 1/3 + 1/69.” The 4-cycle 11–13–12–14–11 puts this witness outside the separate “Conjecture 1.3. Every cubic graph G of order n and girth at least six satisfies γ(G) ≤ n/3.”",
  "check_next": "For the matching upper bound, check the 37-vertex set consisting of 0 and the triples {b+1,b+4,b+6} for b = 10,18,…,98. Before attributing this exact graph to [11], compare its claw and rooted lobes with the published construction: the quoted passage records the disproof, not an isomorphism."
}
