{
  "action": "deepen",
  "reason": "Test the missing condition on the seeds before enumerating glued chambers. If a base has both a lattice and the prescribed one-sided polynomial Q, repeating that base works for every number of copies. Indeed, the leading term of Q gives a chamber separated by every hyperplane except the shared singleton h. Its antipode has separation mask {h}. Thus the h-free masks have a maximum and the h-containing masks have a minimum; coordinatewise joins and meets preserve agreement on h.",
  "hypothesis": {
    "idea": "Some nice seed with distinguished singleton h has one-sided polynomial matches and lattice bases, but no base with both. Its two-copy glue is the first candidate to test.",
    "why": "A nonlattice seed base cannot be rescued by gluing. Projection onto that copy has an order-preserving section: set every other coordinate to bottom when h is absent and to top when h is present. A join of two lifted masks would therefore project to a join of the original masks.",
    "compute": "For each reproducible seed/singleton pair, intersect the exact U_B=Q base list with the bases passing the join test. Discard seeds with a common base. For each survivor, test unordered pairs of lattice bases B,C in the two-copy glue: with n seed hyperplanes and V=U_B U_C, the full histogram is V(t)+t^(2n-1)V(1/t), and the target is (1+t)Q(t)^2. Run the synchronized-mask join test on every match. Report a counterexample only with explicit normals, a verified nice partition, and exact exclusions covering every base; if every seed has a common base, rule out self-gluing those seeds for all multiplicities."
  }
}
