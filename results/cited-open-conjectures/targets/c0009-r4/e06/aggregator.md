[
  {
    "idea": "Finish the residual (10,5,40) anchor branches using three blue K₄s sharing the selected edge uv.",
    "why": "This searches a necessary configuration, not a guessed template. Among c≥12 common neighbors, bipartiteness and independence number at most 9 force at least c−9 disjoint blue edges. Three of them give an eight-vertex core that constrains even vertices outside the common neighborhood.",
    "compute": "Start with the 617 unresolved 9-of-11 placements, then the 30 unresolved 8-of-8 branches and one-arc cases with gaps. Enforce an actual matching of size c−9 using the logged rank pairs; do not require it to be induced. For each outside vertex, its mask must miss at least one end of its cyclic gap in each K₄. For each ordered pair of gap-mask types, test both mutual colors on the resulting ten vertices. Use the surviving colors in a full K₄₀ solve with the original linear cut, both anchor degrees ≥25, and all avoidance clauses.",
    "progress_signal": "Count full-order UNSAT placements separately from local rejections. For any model, export the ordered edge mask and independently count (I,R,C): the two red rank patterns on sorted a-sets and the blue perimeter on sorted b-sets. Only (0,0,0) at the conjectured threshold is a counterexample; none is currently verified."
  },
  {
    "idea": "Change the linear cut of a 39-vertex near-miss core before reinsertion; try interval exchanges only after rotations.",
    "why": "This is the cheapest repair of the (10,5,40) seed not covered by the ordered-core exclusion. Rotation preserves every blue perimeter, and extending a fixed ordered core by one vertex is exactly 2-SAT.",
    "compute": "Freeze the logged five-block seed and verify its (1,1,0) certificate. Delete q∈Q, rotate the remaining order, and skip any core already forbidden or retaining an excluded ordered 38-vertex seed subcoloring. For each insertion gap let z_i mean the new edge to i is blue. Every forward blue four-vertex path read cyclically after the gap contributes ¬z_i∨¬z_j on its endpoints. Every otherwise-red alternating pattern through the new vertex contributes the disjunction of its one or two incident z variables. If rotations fail, exchange adjacent intervals of length at least three and recheck both colors on the core before applying the same solver.",
    "progress_signal": "Record genuinely new core orders surviving before reinsertion and the number admitting a satisfying gap. A satisfying assignment yields all 780 edge colors for the independent (I,R,C) count."
  },
  {
    "idea": "Exhaust the specified red-twin lift of the 20-vertex witness at (8,4,24).",
    "why": "This is a fixed graph with no unknown edge colors. Double A0, A1, B4 and D1 in the logged four-block witness. Every blue monotone C₄ would use one vertex from each circular block and project to a forbidden perimeter in the original, regardless of the within-block orders or linear cut.",
    "compute": "Enumerate the 35×180×60×20 distinct block-word tuples and their 24 cuts, reducing by reflection. For red indicator r(i,j), initialize L₂(i,j)=H₂(i,j)=r(i,j). For i<j use Lₖ(i,j)=r(i,j)Σ_{i<t<j}Hₖ₋₁(t,j) and Hₖ(i,j)=r(i,j)Σ_{i<t<j}Lₖ₋₁(i,t). The sums over endpoint pairs at k=8 give I and R exactly; Boolean arithmetic suffices to reject orders before recounting a hit.",
    "progress_signal": "Four block words and a cut with both sums zero give a reproducible (0,0,0) certificate at 24. Exhaustion excludes this lift only."
  },
  {
    "idea": "Merge the triangle-free pentagon searches into one saturation search at (10,3,22) and (11,3,25), starting with one exception.",
    "why": "Both parameters admit an exhaustive exception bound. Write (n,D,S,k)=(22,9,16,3) or (25,10,10,4), where D bounds blue degree and S bounds total degree deficit from D by peeling. Delete the k largest deficits. More than 2D vertices remain, so independence number ≤D forces an odd cycle. If a shortest one had length g≥7, its full degree sum would be at least Dg−Sg/(g+k) but at most 2(n−k)+k⌊g/2⌋, impossible in both cases. Thus a pentagon exists. Its deficit sum is at most ⌊5S/(5+k)⌋, giving n₁+2n₀≤9 at 22 and ≤5 at 25, where nⱼ counts vertices seeing j pentagon vertices.",
    "compute": "Start at 22 with classes (5,4,4,4,4), blue between consecutive classes. Mark two vertices in each of classes 2 and 3, remove the four blue edges between marks, and add z blue exactly to class 0 and the marks. This gives a 93-blue-edge, one-exception test graph. The proposed Wagner graft also has just one exception relative to its marked pentagon, so cover it in the same enumeration. Increase the exception budget in stages. Choose all exceptional incidences; between ordinary vertices put blue exactly on consecutive types with no shared blue exceptional neighbor. This saturation cannot create a triangle and only removes red edges. Reject inconsistent signatures, then search multiset orders without run limits.",
    "progress_signal": "Report saturated graphs and exhausted order families by exception budget. A word with I=R=0 and zero blue triangles is a counterexample. Exhaustion through the stated budget gives an unrestricted upper bound at that parameter, unlike failure of a single blow-up."
  },
  {
    "idea": "At (10,3,22), cover the adjacent-degree-nine branch by two red nonets and four exceptional vertices.",
    "why": "This provides a smaller mask search than the high-exception pentagon cases. At least six vertices have blue degree nine. If two are blue-adjacent, their open neighborhoods are disjoint red nine-cliques A and D. Adjacency of such a pair is a branch condition, not a proven selection rule.",
    "compute": "Enumerate triangle-free graphs on the remaining four vertices T. Each nonet vertex gets a four-bit blue-neighbor mask independent in T. Require an empty mask on each side for the two anchors. Set ad blue exactly when its endpoint masks are disjoint: every added edge is triangle-safe. Quotient by permutations of equal masks before ordering, reject fewer than 91 blue edges or degree above nine, and test both red orientations on the full interleaving. Skip saturated graphs already exhausted in the pentagon search.",
    "progress_signal": "An ordered mask word and the graph on T reconstruct the certificate. Exhaustive failure eliminates the adjacent-degree-nine branch, not the case where the degree-nine vertices are independent."
  },
  {
    "idea": "Join certified smaller colorings across a free crossing matrix, testing contiguous pieces before arbitrary shuffles.",
    "why": "For two contiguous circular arcs, every mixed monotone blue cycle crosses exactly twice. This turns the blue constraints into binary clauses. The strongest immediate density tests are at (12,4,38), joining two 19-vertex witnesses, and (10,5,40), joining two 20-vertex witnesses: at least 232 and 270 crossing edges, respectively, must be blue.",
    "compute": "Try independent tile cuts and reversals, then within-block permutations, rejecting internal obstructions. For internally increasing blue paths P and T with |P|+|T|=b, forbid both last(P)–first(T) and first(P)–last(T) from being blue; include singletons. Add a positive crossing-edge clause for each surviving red pattern in the actual linear cut. The same solver covers (7,5,27): insert a seven-vertex interval into the 20-vertex witness, make its extreme edge blue, and allow internal blue edges only from earlier sources to later sinks. For noncontiguous shuffles at 40, replace the binary blue clauses by full perimeter tests: a mixed cycle can then cross more than twice.",
    "progress_signal": "First test whether the binary clauses alone permit the required crossing-edge count. A surviving matrix is a witness only with its two orders, final cut or shuffle, and independently verified (0,0,0)."
  },
  {
    "idea": "Test the unbalanced Wagner word at (14,3,32) using its one-edge peeling slack.",
    "why": "Multiplicities (3,5,4,4,4,4,4,4) give 191 blue edges, just one above the necessary 190. This is not the excluded balanced, limited-run family. Three label neighborhoods are red 13-cliques, providing cheap order tests before enumerating full words.",
    "compute": "Make blue exactly the label differences ±1 and 4 modulo 8. Order the thirteen copies of labels 1,4,7 first. For each other label, reject insertion gaps where those fourteen vertices already give either red orientation. Apply the same test to the neighborhoods of labels 2 and 5. Interleave surviving copies without a run limit. In either peeling direction, reject a word once missed deletions exceed one across the twelve rounds; use the interval recurrence for final red counts.",
    "progress_signal": "Track clique orders with jointly feasible gaps, not just individually placeable labels. A full multiplicity word with I=R=0 certifies the result because the blue graph is triangle-free."
  },
  {
    "idea": "Search six circular red cliques at (10,5,40) with Boolean-product closure.",
    "why": "For block sizes (7,7,6,7,7,6), a blue monotone C₅ must visit five distinct blocks and skip exactly one. This makes its exclusion exact by construction while leaving six adjacent-block matrices free.",
    "compute": "Let Aᵢ be blue from block i to i+1 modulo six. Make opposite blocks completely blue. From x in block i to y in i+2, make xy blue exactly when (Aᵢ₊₂Aᵢ₊₃Aᵢ₊₄Aᵢ₊₅)[y,x]=0 over the Boolean semiring. For each block pair of sizes s,t require blue matching number at least s+t−9, or its union contains a red ten-clique. Search all linear cuts with red-path avoidance clauses. For a cheaper first pass, require a blue edge from each block's last vertex to the next block's first; relax this optional restriction before claiming exhaustion.",
    "progress_signal": "Export the six row-mask lists and cut. Recount I and R by interval sums and C by Σ_{i<j}U[i,j](U⁴)[i,j] for strictly upper-triangular blue adjacency U using integer arithmetic."
  },
  {
    "idea": "At (10,5,40), replace the five red seed blocks by blocks containing seven prescribed disjoint blue edges.",
    "why": "Put respectively 2,1,1,1,2 disjoint consecutive blue edges inside five blocks of eight, with all other internal edges red. After any two vertex deletions at least five disjoint consecutive blue edges remain. Separating them needs five cuts, so no retained 38-vertex order can be a subcoloring of the five-red-block seed.",
    "compute": "Enumerate matching positions and solve for interblock colors with first-to-last edges initially red. Reject existing blue perimeters. Then make a first-to-last edge ij blue exactly when (U⁴)[i,j]=0 in that initial blue matrix. This simultaneous completion is safe: a perimeter with two first-to-last edges would use only those blocks and need a three-vertex blue path inside one matching. Impose both red avoidance tests on the completed graph.",
    "progress_signal": "Count matching layouts admitting full completions rather than layouts surviving local checks. Publish all 780 ordered edge bits only for an independently recounted (0,0,0)."
  }
]
