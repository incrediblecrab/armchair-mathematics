{
  "action": "deepen",
  "reason": "A proper 3-edge-coloring rules out an entire class of deletion blocks at every order. This narrows the order-18 search and tests arms substantially larger than the order-19 census.",
  "hypothesis": {
    "idea": "Delete a vertex x from a non-3-edge-colorable cubic graph H of order 18. Use one neighbor a as the root and attach exact L or R caps at the other two. Such an arm may lack both guarantees and obstruct a three-arm hub.",
    "why": "For a 3-edge-colorable H, omit the edge color of xa and alternate on the remaining even-cycle factor. Write s=±1 for the spin of x. Deleting x leaves weight −s, the two cap terminals have spin −s, and both remaining neighbors of a oppose a. With opposite ports, LL gives total weight s and LR gives −s. Orient a white: weight −1 gives L; weight +1 gives R because flipping the coloring also gives a valid black root of weight −1. For RR, instead omit the edge color from x to one cap terminal and orient x black. The root and the other terminal are white. The latter's opposite R port contributes −1; the omitted-edge terminal has two opposite internal neighbors, so its R cap can contribute +1 regardless of its spin. The total is −1 with a white root, giving L.",
    "compute": "Enumerate connected H−x from the remaining order-18 graphs up to symmetry, retaining the root choice and cap assignments. Test O(−1) first, then O(+1) and S(−1) where needed. For any arm lacking both guarantees, compute its full O/S weight sets and test triples with repetition, including known profiles. A hub fails exactly if no sum is −3, −1 or 1 using at most one S. For a failing triple, emit the expanded edge list, check simplicity and cubicity, and independently certify UNSAT for the balanced coloring constraints."
  }
}
