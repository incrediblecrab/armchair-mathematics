{
  "action": "deepen",
  "reason": "The search covered small cubic kernels and cuts of size one and two. A three-edge cut lets us test larger graphs for every possible weight obstruction while tracking only eight terminal states per side.",
  "hypothesis": {
    "idea": "Two individually (8,3)-colorable planar pieces may have incompatible fractional colorings when joined by three matching edges. Search pieces with three distinct cofacial degree-two terminals, including pieces with adjacent terminals.",
    "why": "Record which terminals occur in a sampled independent set as a three-bit mask. The joined graph meets the 3/8 marginal bound exactly when the two pieces admit distributions meeting that bound whose masks can be coupled to be disjoint across the matching. This tests fractional colorability itself, not just whether two discrete colorings glue.",
    "compute": "Build a library of small pieces and pair them in planar boundary orders, prioritizing joins beyond 20 branch vertices. For each pair, solve an LP with local independent-set probabilities and coupling variables only for disjoint mask pairs. For any infeasible join, output its edge list, verify planarity, triangle-freeness and maximum degree, and extract integer vertex weights. Certify the strict inequality 8A<3Σw by computing each side's maximum weight for each exact terminal mask and maximizing the sum over compatible masks."
  }
}
