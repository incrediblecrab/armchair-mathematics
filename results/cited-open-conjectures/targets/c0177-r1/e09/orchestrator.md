{
  "action": "extremes",
  "reason": "The cover and splice searches exclude large families but leave no general lower bound on the order of a counterexample. An exhaustive search through 20 vertices would either find a smallest obstruction or give such a bound for all connected subcubic graphs, not just cubic ones.",
  "hypothesis": {
    "idea": "Test every edge-maximal connected simple subcubic graph of minimum degree two through order 20, with a separate check for proper spanning subgraphs of Petersen.",
    "why": "A leaf can always be restored with A or B without changing distances among old vertices. After stripping leaves, add edges between nonadjacent degree-two vertices until none remain; a colouring of the resulting graph restricts to the original. The remaining degree-two vertices form a clique, so apart from the triangle there are none, one, or two adjacent ones. If saturation lands on Petersen, every proper spanning subgraph lies in Petersen minus an edge.",
    "compute": "Search by increasing order. Generate the cubic cases directly. For the other cases, subdivide one edge of a connected cubic multigraph once or twice, retaining simple outputs; allow a parallel edge in the kernel, or a loop subdivided twice. Suppressing the degree-two path proves this generation is exhaustive. Check Petersen minus an edge explicitly (all edges are equivalent). Record counts by order and degree pattern, verify SAT witnesses using original-graph BFS distances, and retain an edge list and independently checked full-CNF refutation for any non-Petersen UNSAT hit."
  }
}
