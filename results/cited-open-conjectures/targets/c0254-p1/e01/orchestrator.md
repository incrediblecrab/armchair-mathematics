{
  "action": "team",
  "reason": "It suffices to search connected graphs: if every component admits imbalance 0 or ±2, reversing colors independently in the components gives total imbalance at most 2. Petersen is a useful control: ruling out an exact bisection alone is not enough.",
  "hypothesis": {
    "idea": "A counterexample may arise if small pieces each admit near-balanced colorings, but joining them forces their imbalances to have the same sign.",
    "why": "The missing ingredient would be a correlation between boundary colors and signed imbalance. Tracking only the minimum absolute imbalance of each piece would discard exactly that information.",
    "compute": "Run three searches in parallel: (1) tabulate one-terminal pieces and join unlike pieces in bridge trees; (2) tabulate two-terminal pieces and close chains into rings to test whether the imbalance accumulates; (3) independently enumerate small connected simple cubic graphs using a not-all-equal constraint on every triple consisting of a vertex and two of its neighbors. For each piece retain every attainable tuple of terminal colors, monochromatic neighbor counts at the terminals, and signed imbalance d=|B|-|W|. When joining, reject counts above one and add imbalances. For any hit, return the explicit edge list and a reproducible exact certificate that neither d=0 nor d=2 is attainable; color reversal covers d=-2."
  }
}
