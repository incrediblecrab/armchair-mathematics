{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Question 7.1. For a connected graph H, is it true that the maximum density of an H-intersecting family of graphs on vertex set [n] for every n ≥ |V(H)| is precisely 2^{−e(H)}, if and only if H is vertex-transitive?",
  "reason": "Section 1 requires that the intersection “contains a copy of H”, not an induced copy, and Question 7.1’s “for every n ≥ |V(H)|” includes n = 14. The listed nonedges form a prism with columns (1,2), (3,4), …, (13,14); rotating columns and swapping rows act transitively on H, and its degree 10 forces it to be connected. The union of two omitted matchings consists of even cycles and paths, counting isolated vertices as paths. Embed each 2r-cycle around a separate block of r consecutive prism columns, then place the paths consecutively along a Hamilton path of the remaining columns, if any; taking complements proves that every intersection contains H. The matching recurrence M_j = M_{j−1} + (j−1)M_{j−2} gives 568,504 + 13·140,152 = 2,390,480 members, exceeding the canonical 2^{91−70} = 2,097,152. Immediately after Question 7.1 the authors write, “This characterization is likely far from correct, yet, somewhat surprisingly, we know of no counterexample in either direction.”",
  "check_next": "For a hand check independent of both programs, trace the two 7-cycles on the odd and even labels and the seven rungs in the nonedge list; the block embedding then covers every pair of matchings without enumerating profiles."
}
