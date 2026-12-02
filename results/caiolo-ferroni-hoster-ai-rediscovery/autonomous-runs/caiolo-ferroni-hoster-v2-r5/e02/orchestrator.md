{
  "action": "team",
  "reason": "The strongest exclusions concern families with highly regular flat incidences. Test three different incidence structures in parallel, starting with the 16-edge cographic example, whose quartic gamma polynomial is small enough to check exactly.",
  "hypothesis": {
    "idea": "Look for a failure in cographic matroids, paving matroids with unequal large hyperplanes, or nested matroids with alternating coloop and free-extension steps.",
    "why": "These families vary different parts of the flag counts: cographic flats reflect overlapping cycles, paving hyperplanes change only flags visiting rank r−1, and nested extensions can change several ranks at once.",
    "compute": "1. Start with M*(K4,4), then K3,6 and single-edge deletions of these graphs. Enumerate cographic flats as complements of bridgeless edge sets; for connected G use r*(F)=|F|+1−c(E\\F), counting isolated vertices. 2. At ranks 7–12, prescribe large paving hyperplanes as sunflowers with common core of size 0 through r−2 and unequal petal sizes. Complete them by taking every uncovered (r−1)-set as a hyperplane. Compute flags through each hyperplane from its size. 3. Search nested matroids of ranks 9–13 with alternating short and long runs of coloop additions and free extensions. Update flag counts by the product with the two-element chain for a coloop; for a free extension, truncate that product back to the old rank. In all branches compare the negative Sturm root count of the squarefree part of G with its degree. For any deficit, retain the explicit graph, hyperplanes, or extension word and independently certify H* by direct kernel inversion and exact root counting."
  }
}
