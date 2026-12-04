[
  {
    "idea": "Search for four incompatible marks on a 13-vertex core before solving a fractional-coloring LP.",
    "why": "This has the cheapest exact rejection test: six vertex pairs suffice. The existing evidence favors the fractional bound; none of these proposals supplies a counterexample.",
    "compute": "Take H=GP(7,2)−b₂−a₀a₁, or delete the closed neighborhood of a degree-two vertex from a tight 16-core and verify |H|=13, α(H)=5. Add one to four vertices, retaining legal planar triangle-free subcubic graphs, and complete the new vertices to a four-set T with old vertices. For each nonadjacent x,y in T compute |{x,y}∩V(H)|+α(H−(N_G[x]∪N_G[y])).",
    "progress_signal": "If every pair value is at most four, no independent set taking five core vertices takes two marks. For w=3·1_H+1_T, enumerate the exact maximum: α_w≤16 and 8·16=128<129=3w(V)."
  },
  {
    "idea": "Test two or three path constraints on a single host distribution.",
    "why": "Separate terminal intervals can each pass while their joint constraints fail. The smallest new search starts from one specified 16-core rather than generating larger marked pieces.",
    "compute": "In graph6 `OqMB?KO?G@?A?B?@?AO?B`, delete three disjoint edges, re-pair their endpoints, and insert paths of lengths 2,2,3. Retain legal completions. On the edge-deleted host solve one rational independent-set LP with all marginals 3/8. Require overlap at least 1/8 for each length-two pair and at most 1/4 for the length-three pair. The same test applies to simultaneously drawable length-two and length-three paths on chorded-cycle hosts with (n,α)=(24,9) or (29,11).",
    "progress_signal": "Individual feasibility but joint infeasibility isolates a new obstruction: the inequalities are sufficient because disjoint path interiors can be filled conditionally on the host set. Extract integer weights on the completion and verify 8α_w<3w(V)."
  },
  {
    "idea": "Replace a cubic vertex or an induced three-vertex path by a pentagon.",
    "why": "A pentagon can contribute at most two vertices but must average 15/8. Its allowance for blocked positions is therefore only 1/8, giving a cheap filter before the full LP.",
    "compute": "Start with the six tight 16-cores. Attach the three neighbors of a deleted cubic vertex to consecutive pentagon vertices, or match the five distinct outside neighbors of a deleted cubic path to a pentagon in exposed face order. For host set I let A(I) be the unblocked positions. At exact host marginals 3/8 minimize E[2−α(C₅[A(I)])]. If the minimum is at most 1/8, test the full rational marginal LP on compatible pairs (I,J), J independent in C₅[A(I)].",
    "progress_signal": "A deficit above 1/8 rules out extension; a smaller deficit alone does not establish feasibility. Certify any failure by integer weights and the exact maximum of w(I)+α_w(C₅[A(I)]) over host sets I."
  },
  {
    "idea": "Test adjacent additions across a four-edge cut, skipping small caps already covered by the terminal census.",
    "why": "Adjacent new vertices need disjoint probability mass. The proposed 15-vertex cap at a₁,a₂,b₄ of GP(7,2)−b₂−a₀a₁ is already excluded: removing the two internal vertices of a₆–a₀–b₀–b₅ leaves a connected 13-vertex marked piece covered by the length-three test.",
    "compute": "From each of two tight cubic 16-cores delete adjacent vertices, leaving connected pieces. Match the four exposed neighbors in planar order, subdivide two consecutive joining edges once, and join their subdivision vertices x,y. On H=G−{x,y}, let A,B mean avoidance of the respective old neighbor pairs. Solve the exact marginal LP with P(A),P(B)≥3/8 and P(A∪B)≥3/4; these conditions are necessary and sufficient.",
    "progress_signal": "If the joint test fails, verify the integer witness by maximizing separately over sets taking neither new vertex, x alone, or y alone. These three cases give α_w exactly."
  },
  {
    "idea": "Seek six marks of maximum-set capacity two in a tight 24-vertex graph.",
    "why": "Unlike a forbidden pair, a forbidden triple can exist even when every nonadjacent pair extends to a maximum set. Three marked centers provide one forbidden triple before the search for the other marks begins.",
    "compute": "To Q=GP(7,2)−b₂−a₀a₁ add three cubic claws sharing exactly one leaf between two claws, or add three disjoint claws to Q−v for each v. Enumerate legal leaf-to-core and leaf-to-leaf edges, retaining planar triangle-free graphs of maximum degree three with α=9. For each six-set S containing the centers, compute its largest intersection with an independent nine-set.",
    "progress_signal": "An intersection maximum of at most two gives w=4+1_S. Nine-sets weigh at most 38, and smaller sets weigh at most 4·8+6=38. Report the edges, S and exact α_w; 8·38=304<306=3w(V)."
  },
  {
    "idea": "Merge the tetrahedral gluing proposals into one exact port-trace search.",
    "why": "Start with four copies of Q=GP(7,2)−b₂−a₀a₁ using ports a₁,a₂,b₄. At marginals 3/8 each copy must use a five-set with probability at least 7/8, so all four must do so simultaneously with probability at least 1/2. The adjacent ports forbid the log's common all-three trace.",
    "compute": "Test the K₄ port assignments up to symmetry. For each block j and attainable port trace s, tabulate M_j(s), the maximum local weight with exactly that trace. The global α_w is the maximum sum of four table entries over trace tuples selecting no two ends of a connector. Minimize this maximum over rational w≥0 with w(V)=1. Reuse the same test for punctured tight cores mixed with the sharp gadget having ports (4,6,6), requiring the repeated bits to agree.",
    "progress_signal": "An optimum below 3/8 gives a reproducible certificate: publish the assignments, scaled integer weights and maximizing trace-table sum. Failure of the common trace alone is not evidence of a counterexample."
  },
  {
    "idea": "Screen the 28-vertex planar relatives of GP(7,2) before adding gadgets.",
    "why": "Both seed searches are small: 256 spanning-tree-normalized two-sheet signings, and 14-letter cyclic words with five L and nine R up to dihedral symmetry. Skip the known feasible GP(14,2) control.",
    "compute": "For each planar lift, average weights over sheet exchange and normalize the 14 base weights to sum to one. Enumerate feasible occupancy vectors in {0,1,2}¹⁴: neighbors of doubled vertices must be empty, and adjacent singletons must satisfy the signed sheet constraints. For a cyclic word, use an outer 14-cycle with spokes to inner vertices, joining each letter class cyclically on its own side. Condition on the selected outer indices and solve the two remaining rim weighted-independence problems exactly.",
    "progress_signal": "Minimize the resulting maximum by rational LP. The strict thresholds are 3/4 for the lift normalization, whose total lifted weight is two, and 3/8 for unit total weight on a word graph. Record the signing or word and verify the integer maximum."
  },
  {
    "idea": "Test odd rings of opened GP(8,2) pieces by a four-state recurrence.",
    "why": "This tests whether compatible choices close around an odd cycle. Repeating the same piece and matching makes rings of lengths 3, 5 and 7 inexpensive to compare without enumerating their global independent sets.",
    "compute": "Delete the ends of a spoke, outer edge or inner edge of GP(8,2), grouping exposed neighbors by deleted endpoint. Match each right pair to the next left pair and retain planar rings. By cyclic averaging use the same local weights on each copy, of local sum one. For two-bit masks s,t, let F[s,t] be the maximum local weight with right mask t and left mask disjoint from the preceding right mask s, in matching order. The largest diagonal entry of the mth max-plus power is exactly α_w.",
    "progress_signal": "A rational optimum below 3m/8 is a hit. The deleted edge, matching, ring length, integer weights and four-by-four table suffice to reproduce the certificate."
  },
  {
    "idea": "Move the forbidden-pair claw search to order 32, filtering tight 24-vertex residuals before generating attachments.",
    "why": "The order-24 route can be eliminated. Write B=C₈+{04,37}. The unique 21-edge tight 16-core is two B's joined by a bridge. Any tight connected eight-vertex component with at least three spare slots is also B: bridging it to B gives a tight 16-core with at most 21 edges. A claw sees at most two slots of B in one face, since its subdivided K₄ edges are opposite. A remaining degree-two vertex and two chord endpoints give an avoiding triple, even if a bridge endpoint must also be avoided. An eight-component with at most two slots retains a triple by R(3,3)=6. Thus both the connected and disconnected order-16 residuals supply six avoiding vertices; three leaves and the opposite center give ten, contradicting tightness at 24.",
    "compute": "For each tight 24-vertex residual R with at least six spare slots, require each claw's proposed leaf-neighbor set to hit every independent nine-set of R. Only then enumerate jointly planar, degree-compatible attachments, including edges between opposite claws' leaves. Retain α(G)=12 and test the exact convex hull of maximum-set incidence vectors.",
    "progress_signal": "A triple T meeting every twelve-set at most once gives the short witness w=2+1_T, with 8α_w≤200<201=3w(V). If no such triple exists, the convex-hull test can still yield a different integer witness."
  },
  {
    "idea": "Use two facial seven-cycles as a fixed weight support in a 24-vertex annular search.",
    "why": "This is a larger generation task, but each candidate needs only 49 residual tests. The two cycles must average 21/4 selected vertices between them, more than five.",
    "compute": "Generate legal annular completions of two induced, mutually nonadjacent seven-cycles with ten other vertices. Keep α(G)=9 and let T be the 14 ring vertices. For each union S of an independent triple from each ring, compute α(G−(T∪N(S))). Reject if any value is at least three; in particular, six untouched vertices already force rejection by R(3,3)=6.",
    "progress_signal": "If all 49 values are at most two, every nine-set takes at most five ring vertices. With w=1+1_T, smaller sets also weigh at most 8+6=14. The exact weighted maximum then certifies 8α_w≤112<114=3w(V)."
  }
]
