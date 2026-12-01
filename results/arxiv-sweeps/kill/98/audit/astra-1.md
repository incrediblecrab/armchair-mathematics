{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, Introduction (unnumbered conjecture following (1)): “Subsequently, Ivančo and Jendrol’ [14] conjectured that this lower bound is attained by every graph except K₅. More precisely, they conjectured that tes(G) = max{⌈(|E(G)| + 2)/3⌉, ⌈(∆(G) + 1)/2⌉}, which they subsequently proved to hold for all trees.”",
  "reason": "The witness is a “finite simple graph” (§1) with a “nonempty edge set” (§1, immediately before (1)): its degrees are (4,4,4,4,4,0), giving ten edges and a predicted strength of max{4,3} = 4. Its six vertices make it nonisomorphic to K₅, so “every graph except K₅” includes it, even though adding the isolate changes no edge weight. With labels at most 4, the ten distinct weights must exhaust 3 through 12. Weights 3 and 4 require two distinct edges among clique vertices labeled at most 2, while weights 11 and 12 require two among those labeled at least 3; each group therefore needs at least three vertices, but the clique has only five. Strength 5 is attainable: clique labels (1,1,2,4,4) give sorted endpoint sums (2,3,3,5,5,5,5,6,6,8), which can be raised respectively to weights 3 through 12 using edge labels from 1 to 5.",
  "check_next": "Before attributing this counterexample to the original 2006 formulation, check [14]’s conjecture and standing conventions for a connectedness requirement or an exclusion of isolated vertices; neither appears in the supplied formulation."
}
