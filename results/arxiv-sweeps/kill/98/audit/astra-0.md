{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered conjecture following (1)): “Subsequently, Ivančo and Jendrol’ [14] conjectured that this lower bound is attained by every graph except K₅. More precisely, they conjectured that tes(G) = max{⌈(|E(G)| + 2)/3⌉, ⌈(∆(G) + 1)/2⌉}, which they subsequently proved to hold for all trees.”",
  "reason": "The Introduction defines the labeling for “a finite simple graph G” and introduces (1) with “For every graph G with a nonempty edge set”; K₅ ⊔ K₁ meets those conditions and has six vertices, so it is not the named exception. The isolate changes no edge weight, and the ten edges and maximum degree four give the predicted value max{4,3} = 4. With labels at most 4, the ten weights must exhaust 3 through 12, so the extremes force two clique vertices labeled 1 and two labeled 4. If the fifth clique label is at most 2, only the edge joining the two 4s can supply either 11 or 12; if it is at least 3, only the edge joining the two 1s can supply either 3 or 4. Thus 4 is impossible, whereas clique labels 1,2,3,4,5 suffice: assigning weights 4 through 13 to the edges in nondecreasing order of endpoint-label sum requires edge labels only from 1 through 4.",
  "check_next": "Check the original conjecture and standing graph conventions in [14] for a connectedness assumption or an exclusion of isolated vertices before attributing this counterexample to the 2006 source rather than its literal restatement here."
}
