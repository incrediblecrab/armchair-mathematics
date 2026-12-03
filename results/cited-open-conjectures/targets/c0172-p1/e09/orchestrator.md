{
  "action": "deepen",
  "reason": "The two-quadrilateral K₂,₄ example fails for a simpler reason than cap incompatibility: degree-three vertices alone force one pole to see at most two colors. Frame F is closed for arbitrary cap pairs, so search directly for that local obstruction with only one nontriangular face.",
  "hypothesis": {
    "idea": "There is a near-triangulation in which the degree-two and degree-three constraints already prevent one degree-four or degree-five vertex v from seeing three colors.",
    "why": "Build an inequality graph H on the same vertices by making the neighbors of each protected degree-two or degree-three vertex a clique. For a triple T of neighbors of v, a four-coloring satisfies those protected stars and gives T three distinct colors exactly when H with a triangle added on T is four-colorable. Thus a degree-four target needs only four exact noncolorability certificates. No properness is imposed on the original graph.",
    "compute": "Enumerate small plane cores of protected stars and a marked target in increasing order, using the two-quadrilateral example as a positive control for the color test. Keep cores for which every triple test is UNSAT. Try each face as outer and triangulate the others without adding neighbors to any protected center or to v: on a nontriangular simple face, a protected corner forces the diagonal between its predecessor and successor. For a successful completion, publish the facial walks and independently count unrestricted valid maps on the final graph. If none completes, report the exact core bounds searched."
  }
}
