{
  "action": "deepen",
  "reason": "The seven-item obstruction shows why bounding tier discrepancies can discard fair histories. Searching with the actual deficit and repair avoids that error, and a dominance argument makes the search exhaustive over word length without choosing a cutoff.",
  "hypothesis": {
    "idea": "Test whether three agents with magnitudes 0, 2, and 3 admit a counterexample of any length. Start with the seven-item obstruction’s columns and their agent permutations, then enlarge to all common-sign columns over these magnitudes.",
    "why": "For each fair history, the coordinates (9−D_i, R_i) are nonnegative integers because D_i≤3R_i≤9. Larger coordinates are better, and this dominance persists under any common suffix with the same recipients. Finite frontiers are well-quasi-ordered by coverage: F covers E if every state in E is dominated by one in F. A shortest failing word cannot have a later frontier covering an ancestor, since deleting the intervening block would leave a shorter failing word. Thus ancestor pruning terminates for each finite alphabet.",
    "compute": "Breadth-first search from the empty prefix. Extend each frontier by each column, try all three recipients, retain exactly the states with D_i≤3R_i for every agent, and discard dominated states. Record the covering ancestor for each pruned branch. If a frontier empties, output its ordered matrix and independently certify it by the disjoint-mask partition test. If the search closes, verify the coverage transitions and report the exact alphabet excluded; an interrupted search is not an exclusion."
  }
}
