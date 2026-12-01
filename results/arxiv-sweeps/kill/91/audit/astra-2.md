{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (Reed’s conjecture, unnumbered): “In 1996, Reed [16] conjectured that γ(G) ≤ ⌈n/3⌉ for every connected cubic graph of order n.”",
  "reason": "The extraction matches §1’s conventions, “All graphs are finite and simple unless explicitly called multigraphs” and “A graph is cubic if every vertex has degree three”, and the Abstract’s definitions, “every vertex outside S has a neighbor in S” and “the minimum size of a dominating set of G”. The six 17-vertex lobes attached to a four-vertex claw give a connected simple cubic graph on 106 vertices; its 4-cycle 11–13–12–14–11 violates “girth at least six” (Conjecture 1.3 and Theorem 1.5), not a hypothesis of Reed’s conjecture. In block 10–17, the only pairs that dominate vertices 10–15 are {11,15} and {12,15}; neither dominates 16 or 17, and the same holds in every translated block. If lobe root 4 is unselected, each of its two blocks needs at least three choices to cover 16 or 24 respectively as well as its six original vertices; if 4 is selected, taking only two per block leaves 17 and 25 undominated. Thus each lobe costs at least six, and dominating 0 requires another vertex from {0,1,2,3}, giving γ(G) ≥ 37 > ⌈106/3⌉ = 36. The refutation is known: §1 says Kostochka and Stodolsky [11] “disproved the conjecture by constructing a sequence of connected cubic graphs”; this does not by itself identify the exact 106-vertex witness.",
  "check_next": "For the matching upper bound of 37, check that 0 and the translates of {14,15,16} in all twelve eight-vertex blocks dominate the graph, including every lobe root. Compare the construction with [11] and [9] before attributing this exact graph to either source."
}
