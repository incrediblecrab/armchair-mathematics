{
  "action": "deepen",
  "reason": "At ten points, every secant direction reduces the occupied-line count by exactly two or four. A rotating projection tests more than parity: points that coincide must be consecutive in projection order. This can prune configurations before solving for coordinates, without assuming a grid or a prescribed planar shadow.",
  "hypothesis": {
    "idea": "Test whether a ten-point counterexample admits two compatible projection sweeps: one on the planar quotient by a secant, and one on the spatial points above each quotient event.",
    "why": "In the outer sweep, each coincidence reverses a consecutive block of quotient sites. At such an event, take x along the common chord direction and h along the original secant. Within each occupied plane, sweep the scores h−tx. Fiber order reverses from t=−∞ to +∞, but order within each fiber stays fixed. At each collision time, the sum of block sizes minus one per block, across all planes, is exactly 10−n(d′) for the corresponding spatial secant d′.",
    "compute": "Split exhaustively: if any secant has reduction four, anchor there and use six quotient sites; otherwise use eight sites and require every inner reduction to be two. Enumerate ordered positive fiber sizes summing to ten. Search outer permutations from identity to reversal, crossing each pair once and leaving four or six blocks at each event, including singletons. Retain a move only if its inner sweep can reverse fiber order by consecutive block reversals with allowed total reduction. Memoize inner tests by ordered fiber sizes. For surviving patterns, solve the parallelism and order constraints exactly; accept a realization only after checking all secant line counts and all cross-product dot-product counts."
  }
}
