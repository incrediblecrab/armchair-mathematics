{
  "action": "swarm",
  "reason": "The remaining sporadic actions can be tested independently. The key is to score each possible class fusion separately: pooling them can make a stabilizer appear to meet classes that no single embedding meets.",
  "hypothesis": {
    "idea": "Some unresolved sporadic stabilizers may have a uniquely determined derangement count even when their class fusion is ambiguous.",
    "why": "Two fusions that miss different classes give the same count if the missed classes have the same multiset of centralizer orders. In that case the embedding ambiguity need not be resolved.",
    "compute": "Split the outstanding sporadics by group, starting with J3, He, Ru and O'N. For each untested maximal H, use the zeros of its coset permutation character if available. Otherwise, when both character tables are available, enumerate a certified exhaustive set of compatible class fusions f from H to G. For each f compute D_f as the sum of the sizes of G-classes outside its image. If 325 min_f D_f ≥ 89|G|, exclude the action. If all f give one subthreshold count, report G, H, the fusion-independent exact count and the integer comparison. If the counts differ and any is subthreshold, verify the actual embedding before claiming a counterexample."
  }
}
