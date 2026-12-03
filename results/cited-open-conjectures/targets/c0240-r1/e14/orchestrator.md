{
  "action": "deepen",
  "reason": "The evidence favors the formula, but order 29 is the first unresolved order for ten-point complements. One final search can target exactly the remaining cases: overlap at least six and a family of at least 1,025 distinct omissions.",
  "hypothesis": {
    "idea": "Every remaining ten-point host D in Z/29 admits a binary rank certificate or has an exact compatibility bound of 1,024.",
    "why": "The last row of a rank certificate need not be guessed. If a nine-row binary matrix has rank nine on each translate, each translate has a unique nonzero column relation. A tenth row completes every translate to rank ten exactly when it has dot product one with every such relation.",
    "compute": "Enumerate affine representatives with maximum overlap at least six. Search for nine-row matrices and solve the 29 last-row equations over F₂. For each uncertified host, enumerate all 29·1,024 host-subset incidences, deduplicate omissions, discard those with fewer than three hosts by the established bound, and weight each distinct host mask by its omission count. Search for a pairwise-intersecting mask clique of weight at least 1,025. Report a counterexample only with n, B, explicit maximal omissions, a witnessing shift for every generator pair including self-pairs, and an exact distinct downward-closure count above 1,024."
  }
}
