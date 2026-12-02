{
  "action": "deepen",
  "reason": "Test the first class beyond copaving: matroids whose hyperplanes have at most r+1 elements. The new hyperplane restrictions have corank two, so their maximal chains can be counted exactly without enumerating their flats. This tests a new source of root collisions rather than refining a binary family that already has exact separators.",
  "hypothesis": {
    "idea": "A hyperplane with two excess elements can contribute either one chain layer of size three or two layers of size two. Test whether mixing these patterns breaks the copaving separators.",
    "why": "For a restriction N of rank r−1 on r+1 elements, Q=N* has rank two and is specified by its loop count and parallel-class sizes. Descending one step in a maximal chain of N removes a circuit C of Q and replaces Q by Q/C. The only choices are a loop, a pair from one parallel class, or a triple from three distinct classes. Their multiplicities are exact and depend only on the class sizes.",
    "compute": "Enumerate rank-two types starting at r=5. Use circuit contraction to count ordered chain-layer sizes, then apply the label-order and external-label prefix calculation from the copaving test. Check the same separators exactly; passing every prefix excludes the whole class at that rank. A failed prefix is only a lead: prioritize its N in the explicit family M=T_r(N⊕U_{m,m}), m≥1, where N remains a hyperplane. Compute the full Γ_M, and report a counterexample only if flag counts and K⁻¹V agree and an exact Sturm count gives fewer distinct negative roots than the square-free degree."
  }
}
