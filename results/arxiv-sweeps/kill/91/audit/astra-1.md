{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (Reed [16], unnumbered): “In 1996, Reed [16] conjectured that γ(G) ≤ ⌈n/3⌉ for every connected cubic graph of order n.”",
  "reason": "The extraction preserves §1’s conventions, “All graphs are finite and simple unless explicitly called multigraphs” and “A graph is cubic if every vertex has degree three,” and the Abstract’s definitions, “every vertex outside S has a neighbor in S” and “the minimum size of a dominating set of G.” The claw and six attached lobes give a connected simple graph on 4 + 6·17 = 106 vertices, all of degree three; the 4-cycle 11–13–12–14–11 violates Conjecture 1.3’s “girth at least six,” not Reed’s hypotheses. In the block 10–17, the only pairs dominating 10–15 are {11,15} and {12,15}; both leave 16 and 17 uncovered, forcing their external neighbors 4 and 25, and the other block then needs at least three vertices because neither of its corresponding pairs contains 25. By symmetry each lobe therefore needs at least six vertices, and dominating 0 requires one more from {0,1,2,3}, giving γ(G) ≥ 37 > ⌈106/3⌉ = 36. Equality at 37 is attained by choosing 0 and the translates of {14,15,16} in all twelve eight-vertex blocks. The refutation is already known: §1 says “Kostochka and Stodolsky [11] disproved the conjecture by constructing a sequence of connected cubic graphs.”",
  "check_next": "Compare the rooted 17-vertex lobe and the six attachment positions with the construction in [11] before claiming this particular graph is new or identifying it as a published example; the quoted passage establishes the prior disproof, not an isomorphism."
}
