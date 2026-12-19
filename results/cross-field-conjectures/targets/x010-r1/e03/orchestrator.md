{
  "action": "deepen",
  "reason": "The earlier searches chose a design first and then found that the dictionary could match its moments. Reverse the order: compute the dictionary frontier first and test exactly the directions in which an enlarged design could escape it.",
  "hypothesis": {
    "idea": "In an asymmetric triangle or quadrilateral, several off-dictionary sites may improve a dictionary frontier edge together even when adding any one of them does not.",
    "why": "The dictionary moment region is a polygon. Its upper-edge normals, together with the two coordinate directions, give a finite, exhaustive test for a moment pair not weakly dominated by the dictionary. This avoids guessing a moment tradeoff or a graph.",
    "compute": "Screen small rational polygons and rational rates. For each, trace the dictionary frontier by support LPs, then optimize the same normals on an enlarged site set containing rational side subdivisions and interior points simultaneously. For a strict numerical gap, extract an exact feasible design with moments (a,b) and a full-dictionary dual bound C < w₁a+w₂b for the separating normal w≥0; verify every algebraic root and pair inequality exactly. Scale vertically by √(a/b): the design attains minimum a, while any dictionary design attaining a would violate the certified bound."
  }
}
