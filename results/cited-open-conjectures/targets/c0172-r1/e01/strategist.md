[
  {
    "idea": "A hole of length four or five may already suffice if several vertices on its rim drop from degree four to degree three.",
    "why": "Deleting one vertex from a 4-connected triangulation changes only its neighbors' constraints. Each rim vertex that drops to degree three now requires its three remaining neighbors to have distinct colors. Theorem 1.5 allows the deleted vertex to supply the third color at several such vertices simultaneously.",
    "compute": "Enumerate 4-connected plane triangulations on at most 13 vertices with plantri. Delete each inequivalent vertex of degree four or five having at least two degree-four neighbors. On each resulting disk, encode exactly one color per vertex and, for every vertex v and every pair of colors P, require some neighbor of v to have a color outside P. This is exact because the residual minimum degree is three. Impose no edge-properness clauses.",
    "progress_signal": "For the most constrained disks, count which rim color patterns, modulo color permutation, extend to a solution. Zero extending patterns is decisive: retain the marked triangulation, the residual neighbor lists, and a checked SAT refutation. A positive count for every disk rules out the tested range."
  },
  {
    "idea": "A branching tree of triangulated patches may have incompatible requirements at shared edges, even though each patch is colorable on its own.",
    "why": "A degree-two terminal need only see two colors before gluing but may need three afterward. Thus the relevant interface records not just whether the endpoints have equal colors, but which neighbor colors each side can supply.",
    "compute": "Start with a rooted edge. Build a patch rooted at uv from disjoint child patches rooted at uw and wv, identifying w and adding uv. Optionally insert a vertex adjacent to u,v,w inside the new triangle. For each patch retain the attainable root colors and both root neighbor-color masks, with root degrees capped at three; enforce every nonroot vertex's demand. At a join, union the masks at w before checking its demand. Generate by increasing size through 16 vertices, reusing identical tables and retaining a construction for each.",
    "progress_signal": "A table with no row satisfying both final root demands gives an explicit counterexample: its construction tree and recomputable tables certify it. Conversely, if the set of tables closes under both joins and every table has an accepting row, that proves the entire family colorable, beyond the size cutoff."
  },
  {
    "idea": "A cyclic collar of degree-three boundary runs may admit binary coupon colorings but no two whose XOR is also a coupon coloring.",
    "why": "Write four colors as two bits. A neighborhood sees at least three colors exactly when the first bit, second bit, and their XOR are all nonconstant there: every pair of four colors is a fiber of one of those three tests. This detects a global incompatibility without assuming properness.",
    "compute": "Triangulate an inner m-cycle a_i for m=4 or 5; optionally subdivide all its triangular faces by face centers. Make an outer cycle with marked vertices t_i, placing 0, 1, or 2 extra vertices on each arc from t_(i-1) to t_i. Join a_i to every vertex of that arc, including its ends. Test inequivalent choices on at most 18 vertices. These disks have minimum degree three. Enumerate the binary assignments S that fix a_0 to zero and are nonconstant on every open neighborhood. Compute T = sum over x,y in S of 1[x XOR y is in S] by integer XOR convolution.",
    "progress_signal": "T is the exact number of four-colorings normalized at a_0. A small T/|S|² identifies collars where few binary solutions are compatible; T=0, together with the cap diagonals, arc lengths, face-center choice, and reproducible binary enumeration, is a counterexample certificate."
  }
]
