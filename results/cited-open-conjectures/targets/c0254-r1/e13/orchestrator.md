{
  "action": "deepen",
  "reason": "For bridged order-24 kernels, the only split not covered by the earlier cap tests is 19+5 with the subdivision on the 19-vertex side. The five-vertex side is unique, so this case can be tested exactly without enumerating order-24 kernels.",
  "hypothesis": {
    "idea": "Every order-19 arm retains L or R after an internal edge is subdivided and the unique order-5 arm is attached to the midpoint.",
    "why": "The order-5 arm is K4 with one edge subdivided. In every valid coloring its port is opposite both internal neighbors, and the other four vertices split 2–2. It therefore acts exactly like a single leaf of weight equal to its color sign. An old weight−1 witness lifts unchanged in weight unless the chosen edge is bichromatic and both endpoints already have a same-color neighbor: otherwise choose a valid midpoint color and give the leaf the opposite color.",
    "compute": "For each order-19 arm, use its weight−1 witnesses to mark all edge orbits they lift, counting the external parent at the old port. On unmarked orbits solve the midpoint-and-leaf model exactly at weight −1 with each old port color. For any double miss, compute the full O/S weight profile and test triples with known arms, including repetitions. Report a counterexample only if an expanded simple cubic graph independently excludes D=−2,0,2."
  }
}
