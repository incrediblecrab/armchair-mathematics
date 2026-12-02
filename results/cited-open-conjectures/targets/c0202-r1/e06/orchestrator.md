{
  "action": "team",
  "reason": "The evidence favors the conjecture, but no reported check covers every consecutive pair at 39, 40, or 47. Complete checks at these lengths are more informative than another sample of cuts.",
  "hypothesis": {
    "idea": "Test every rank-trie split at three lengths in parallel: 39, where a periodic nonconstant predecessor has primitive root length 3 or 13; 40, where several proper periods nest; and 47, where every nonconstant predecessor is primitive. Do not prefilter periodic words: removing one can change which pair is consecutive.",
    "why": "At a split whose right rank interval begins at C, let a be the greatest accepted rank in the left child and b the least in the right. The displayed words differ in one bit exactly when a+b=2C−1. Every consecutive pair crosses exactly one such split.",
    "compute": "Build the minimum-rotation rank DAG at each length, including constants. Verify that accepted ranks are rotation minima and that their count matches Burnside’s necklace count. At each failed reflection, recover the full endpoints and compute the predecessor’s least period and primitive-root weight. For the first nonexempt hit, retain both words and ranks, endpoint rotation checks, and an exact certificate that the open rank interval contains no minimum. Compute the minimum Hamming distance over relative rotations: distance one refutes only the displayed-word claim; distance greater than one with nonconstant endpoints also refutes graph adjacency."
  }
}
