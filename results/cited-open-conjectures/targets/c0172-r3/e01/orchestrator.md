{
  "action": "swarm",
  "reason": "Two obstructions are worth separating: degree-2 and degree-3 vertices can directly force unequal colors, while higher-degree vertices can rule out assignments that satisfy every forced inequality. Both admit exact tests without assuming the coloring is proper.",
  "hypothesis": {
    "idea": "Search for a disk gadget that transmits a color constraint along its boundary and becomes inconsistent when closed into a ring. In parallel, screen small near-triangulations for obstructions that do not have this structure.",
    "why": "Every pair of neighbors of a degree-2 or degree-3 vertex must receive different colors. At an outer degree-3 vertex, this can force an inequality between nonadjacent vertices. Thus the graph of forced inequalities need not be a subgraph of the input.",
    "compute": "First build the forced-inequality graph on each candidate and test its 4-colorability; a K5 in it would give a short certificate. Independently test the full condition on small disks and cyclic strips: use exactly one color per vertex and, for each v with r=min(deg(v),3)>0 and each (r-1)-subset S of the four colors, require some neighbor of v to have a color outside S. Impose no edge-properness clauses. For repeated strips, track boundary colors and the sets of neighbor colors already seen, testing boundary vertices only after their neighborhoods close. Retain any failure with its explicit plane embedding and an exact zero-count recurrence or checkable UNSAT proof."
  }
}
