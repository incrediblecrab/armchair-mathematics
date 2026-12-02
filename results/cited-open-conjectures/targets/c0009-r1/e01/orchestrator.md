{
  "action": "swarm",
  "reason": "Search at the conjectured threshold itself: one avoiding coloring there disproves the formula. Exact SAT is a good first test for small pairs; structured searches can reach larger, asymmetric pairs where exhaustive enumeration is expensive.",
  "hypothesis": {
    "idea": "An avoiding coloring at N = floor((a-1)(2b-1)/2) may exist either as a small unstructured example or as a repeated block construction with exceptional edges near the ends.",
    "why": "The blue monotone cycle is invariant under cyclic shifts of the vertex order, but the red alternating path is not. Testing different cuts of a cyclic block coloring can therefore change red avoidance without changing blue avoidance.",
    "compute": "In parallel: (1) Run unrestricted SAT at N for small pairs in increasing N, covering both parities of a. Use one Boolean per edge. On every sorted a-subset require a blue edge in each of the two reflected red-path candidates; on every sorted b-subset require a red edge among the consecutive pairs and the closing pair. (2) Search cyclic block colorings with variable block sizes, testing inequivalent cuts and boundary-edge changes. (3) For larger asymmetric pairs use the same SAT model with lazy clauses: add a clause only upon finding an actual forbidden embedding, testing blue cycles of exactly b vertices, not at least b. For any hit, export the red edge list and independently count identity red paths, reflected red paths, and blue monotone cycles; the certificate must give (0,0,0)."
  }
}
