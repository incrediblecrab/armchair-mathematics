{
  "action": "deepen",
  "reason": "The cubic (1,2^7) question is settled affirmatively. For (1²,2⁴), the four-edge-cut tests found a common coloring pattern, but they do not address whether restrictions at three-edge cuts can be incompatible around a cycle.",
  "hypothesis": {
    "idea": "Replace vertices of K4 or the Petersen graph with three-port fragments. A mixture of fragments may admit no globally compatible coloring even though each fragment is colorable.",
    "why": "There is an exact interface test. Give each port a temporary pendant edge and record its color and the set of strong colors on internal edges incident to that port. To glue two ports, their pendant colors must agree and their strong-color sets must be disjoint. With distinct ports, these conditions capture every new conflict: two internal edges on opposite sides are at line-graph distance two precisely when both touch the join.",
    "compute": "Delete one vertex from each connected simple cubic graph through order 12 and enumerate its feasible simultaneous three-port signatures, including all color relabelings. For each host, test mixtures of fragments with inclusion-minimal signature sets, allowing every port ordering. If a host has no compatible assignment, expand it to an explicit edge list and independently certify unrestricted (1²,2⁴) UNSAT from line-graph distances. Failure of a prescribed join pattern does not count."
  }
}
