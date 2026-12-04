{
  "action": "swarm",
  "reason": "Start with an exact small-instance census and two targeted searches. Degree-2 and degree-3 vertices force pairwise color inequalities; higher-degree vertices can create obstructions that those inequalities alone miss.",
  "hypothesis": {
    "idea": "Search in parallel for a small obstruction, a non-4-colorable graph of forced inequalities, or triangular patches with incompatible boundary coloring states.",
    "why": "A vertex of degree at most 3 forces all its neighbors to have distinct colors. This gives a cheap obstruction test. For patch searches, retain both the boundary colors and the colors already seen at each boundary vertex, since gluing changes its neighborhood.",
    "compute": "Enumerate small plane triangulations and their single-vertex deletions, and separately test patches glued along outer edges or at cut vertices. For each candidate, encode exactly one color per vertex. For each v with r=min(deg(v),3)>0 and each (r−1)-subset S of the four colors, require at least one neighbor of v to have a color outside S. Impose no edge-properness clauses. For any UNSAT result, retain the explicit adjacency list, a plane embedding with triangular bounded faces, and an independently checked UNSAT proof."
  }
}
