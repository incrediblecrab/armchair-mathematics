{
  "action": "deepen",
  "reason": "At (8,4), the K24 seed is already at the conjectured threshold. Its only two forbidden paths have the same support, giving just 13 initial repair branches that cover every possible avoiding coloring, including mixed recolorings.",
  "hypothesis": {
    "idea": "A small coordinated recoloring of the K24 seed obtained by deleting old labels 4, 12, and 22 yields a counterexample.",
    "why": "Both red paths must lose an edge. Any repair therefore turns blue either one of their four shared edges or a pair consisting of one private edge from each path. If one of these changes creates a blue cycle, at least one of that cycle’s originally blue edges must turn red.",
    "compute": "Extract the common support and test the 13 minimal changes first. Then search all 13 branches by increasing total flip budget: select a surviving forbidden copy and branch on flipping each of its still-unfixed edges, keeping prior flips fixed. If a branch succeeds, output the 276 edge bits and independently count forward red paths, reflected red paths, and blue cycles over all 735471 eight-subsets and 10626 four-subsets. Counts (0,0,0) certify R_ref ≥ 25, contradicting the prediction 24. If no branch succeeds, report only the largest fully exhausted flip budget."
  }
}
