{
  "action": "deepen",
  "reason": "No counterexample has emerged. At n=16, 27 occupied projected cells is the first case not covered by the 28-cell exclusion. It can be tested exactly without assuming that the binary rank persists after deleting a fifth cell.",
  "hypothesis": {
    "idea": "Every 27-point core obtained by choosing one lift from each of 27 cells in C₁₆ × {0,1} modulo vertical displacement 8 has no avoiding six-point extension.",
    "why": "Write each lift as (x,r+8z). A zero sum within the core must use eight points from each row: a full row has horizontal sum 8 modulo 16. For each selection of eight from each row with horizontal sum zero, avoidance therefore requires even total z. These are exact linear equations over F₂.",
    "compute": "Cover all 201376 five-hole masks, recording multiplicities if symmetry is used. Bucket each row’s eight-subsets by horizontal sum modulo 16. For each pair of nonempty buckets at s and −s, impose one equation on their representatives and equate every other subset’s z-parity to its bucket representative’s. Enumerate the resulting kernel rather than assuming its dimension. For each inequivalent lift, retain outside points that individually preserve avoidance; join two if adding both still preserves it. Search for six-cliques, pruning any partial clique as soon as the exact subset-sum DP finds a 16-term zero sum. If six points survive, output all 33 coordinates and independently recompute D₁₆(0)."
  }
}
