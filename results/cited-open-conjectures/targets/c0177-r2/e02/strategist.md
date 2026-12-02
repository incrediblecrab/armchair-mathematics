[
  {
    "idea": "Join Petersen fragments across four edges, then repeat the operation once. The candidate orders are 18 and 26.",
    "why": "Deleting two disjoint edges from Petersen leaves at least four pentagons; deleting two adjacent vertices from another copy leaves four. Each fragment therefore retains odd cycles, while four simultaneous attachments impose distance constraints that a single bridge cannot.",
    "compute": "Starting with Petersen as host, delete two disjoint host edges. In a fresh Petersen copy delete the endpoints of a fixed edge. Match the four exposed host vertices bijectively to the four exposed vertices of the copy. Try all 24 bijections, using one host edge pair per automorphism orbit; deduplicate before round two. On each assembled graph use an exact-one variable assignment per vertex and forbid equal colour c on every distinct pair at BFS distance at most s[c], for s=(1,1,2,3).",
    "progress_signal": "Count which colour tuples on the four host ports extend before and after each first-round join. A sharp drop identifies a restrictive join; zero for even one bijection is decisive. Retain its edge list and a checked LRAT proof for the full-distance encoding."
  },
  {
    "idea": "Search even Hamiltonian cycles with a perfect matching on the even positions and a separate perfect matching on the odd positions.",
    "why": "Every chord contradicts the alternating colouring of the intact rim. After deleting the distance-2 and distance-3 colour classes, each remaining rim path can flip its alternating colouring, but every surviving chord requires its two path flips to differ. This gives a global parity obstruction without relying on a Petersen fragment.",
    "compute": "Use rim lengths 16 and 20: there are respectively 105² and 945² matching pairs before quotienting by rotations and reflections. Screen representatives with the full-distance encoding. For any apparent negative, enumerate every distance-3 colour class B and every maximal compatible distance-2 colour class A. Contract each surviving rim run to one vertex and retain the surviving chords: the residual graph is bipartite exactly when this run graph is bipartite.",
    "progress_signal": "The smallest feasible |B| distinguishes rims repaired by one exceptional vertex of that colour from those needing several. A loop or odd cycle in the run graph for every admissible (B,A), together with the two explicit matchings, certifies a counterexample."
  },
  {
    "idea": "Replace each vertex of K6 by a pentagon, assigning its five neighbours to the five pentagon positions in independently chosen cyclic orders. Join reciprocal positions by an edge.",
    "why": "Every pentagon must contain at least one vertex of the two packing colours, but its diameter is two, so it admits at most one of each. Every pair of pentagons has a direct link: choices that hit all six local odd cycles can still conflict across links or leave a longer odd cycle intact.",
    "compute": "There are 12 cyclic orders up to rotation and reversal at each base vertex. Mark the S6 relabelling orbit of each new order tuple to reduce the 12^6 tuples before solving the 30-vertex graphs. First require exactly one packing-coloured vertex per pentagon. For every failure, rerun the full-distance encoding allowing both packing colours in a pentagon.",
    "progress_signal": "A graph that needs a doubly hit pentagon already disproves the one-representative strategy, not the conjecture. Only unrestricted UNSAT counts; retain the six cyclic orders and a checked proof for that instance."
  }
]
