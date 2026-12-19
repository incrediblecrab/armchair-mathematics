[
  {
    "idea": "Search the three highest-priority k=3, order-15 tuples by joint witness coverage: (7,8,0,3,11), (7,8,0,3,12), then (6,9,0,3,12).",
    "why": "These tuples survive the reported exclusions, and every heavy edge needs an all-high witness shore. In the two 12-edge cases, at least eight witnesses must use the column shore: the required totals of opposite low copies are 44 and 48, while the respective row-side/column-side caps per witness are 3/4 and 2/5.",
    "compute": "Enumerate high-high forests and three disjoint low-low entries. For the 11-edge tuple, try two high columns with the same five low neighbors T and a third with neighborhood (T−{t})∪{x}, x high: the three columns and the ten rows outside T already witness one edge. For each forest require one common pair of mixed blocks whose tight row and column sets together witness every heavy edge. Use interval witnesses only as a first pass; remove that restriction and the twin plant before declaring a tuple excluded.",
    "progress_signal": "A full coverage mask on one matrix merits contraction by a mixed perfect matching. No proposal is a counterexample yet: acceptance requires explicit adjacency and degree pairs, all 121 deletion checks, and a sole-crossing partition for every arc."
  },
  {
    "idea": "Close the two other order-15 branches with different tests: leaf capacity for (8,8,1,3,15), unrestricted rectangles for (7,8,0,5,13).",
    "why": "In the first tuple the 14 unprotected heavy edges form two nontrivial trees, hence have at least four leaves. Their total unused endpoint capacity is only 16·10−14·11=6. In the second tuple there is no protected heavy entry, but restricting witnesses to an all-high shore could miss a solution.",
    "compute": "For the first tuple, check the leaf bound before enumerating matrices. Each low vertex has at least two high neighbors because the three low-low entries touch at least two vertices on each shore. A zero-waste leaf confines one filler to four positions with at most one high position. Waste one confines two fillers to five positions with at most two high: two low fillers need four low-low entries; a high filler contains the other's support, making a shared high entry dispensable off the protected matching. Transpose for column leaves. For the second tuple, enumerate forests and common completions allowing low vertices on both witness shores; require a sole-entry rectangle of size sum 13 for each heavy entry, expansion, and a mixed perfect matching.",
    "progress_signal": "The first tuple's leaf demand is at least 8 against capacity 6; it does not warrant a separate seven-backward-arc or protected-edge enumeration. An exhaustive rejection of the second tuple and the three in the first idea would raise the conditional order bound to 16."
  },
  {
    "idea": "Screen k=4 cost-eight bag optimizers by their eight degree defects before searching larger joins.",
    "why": "Each optimizer gives only 70 four-exit/four-entry splits or 1,680 oriented perfect matchings on the defects before filtering. The displayed optimizer can be skipped for the port join: two of the four bag-9 vertices must have the same port role, giving a heavy K2,2 with common high-degree neighbors, contrary to the heavy-forest condition.",
    "compute": "For other cost-eight optimizers on the logged bags, test each port split X,Y on one half H. For each old e=u→v, delete e and a triple avoiding u,v, add all surviving X→Y shortcuts even if one restores e, and test reachability. This is exact: a witness spending a deletion outside H leaves at most two inside, insufficient to break H−e. Separately, for the four-addition repair, insert an absent oriented matching on the defects in B=I+A. Enumerate deletions preserving minimum matrix degree five and at least 17 high endpoints. Require 4-expansion and a perfect matching containing every expansion-dispensable entry and no low-low entry.",
    "progress_signal": "One split preserving every old arc suffices for the 34-vertex join; each new arc is witnessed by deleting the other three exit tails. A successful rematching instead gives a 17-vertex candidate with just 834 deletion sets to certify."
  },
  {
    "idea": "Merge the order-16 cubic-seed repairs into one degree-preserving switch search, releasing the original matching when seven switches are used.",
    "why": "This changes the core bypasses rather than repeating the excluded bidirected-core augmentation. Five, six, or seven switches reduce the heavy count from 18 to 13, 12, or 11 without introducing a (3,3) vertex.",
    "compute": "Use outgoing masks [57344,10304,20520,36880,45064,18692,9218,35584,1664,1472,833,4258,28,67,39,25], bit j denoting head j. With P high-out and Q high-in, pair deleted P→Q and Q→P arcs and reconnect them as P→P and Q→Q. Start with five core-only switches: 7,620,480 choices before filtering. For seven switches allow deletion of added matching arcs, retain three vertex-disjoint Q→P arcs, and discard heavy supports retaining a perfect matching. Reject loops, duplicates, and heavy cycles.",
    "progress_signal": "At seven switches require the all-high row and column witness masks of the same matrix to cover all 11 heavy arcs. At five or six allow mixed witnesses. Retest all 137 deletion sets and every arc; no criticality certificate carries over from the seed."
  },
  {
    "idea": "Break the excluded k=4 cyclic family by one switch that changes both cross-block supports.",
    "why": "The reverse arcs become a six-edge matching, and the heavy forest becomes one eight-vertex path and three four-vertex paths. Thus the reported UNSAT result for the unchanged orbit supports does not decide this family.",
    "compute": "Use the logged four classes modulo five with reverse orbit Q2(t)→P1(t+δ). Enumerate δ and shift-invariant internal masks with the prescribed degrees containing P2(0)→P2(1) and Q1(0)→Q1(1). Replace those arcs by P2(0)→Q1(1) and Q1(0)→P2(1). Check connectivity and individual arc deletion on the switched graph, without imposing symmetry on cuts.",
    "progress_signal": "Require witnesses for all 16 heavy arcs on one completion, not one representative per old orbit. A hit has 1,351 vertex-deletion checks and 74 further arcs witnessed by degree."
  },
  {
    "idea": "Lift the explicitly switched ten-vertex seed whose heavy support is already a path, before trying unrestricted asymmetric two-sheet repairs.",
    "why": "Unlike lifting the original heavy cycle, this cannot fail merely because every lift retains a heavy cycle. The quotient has only two disjoint low-to-low exits, but they lift to four; quotient failure is not a rejection test for the lift.",
    "compute": "Use masks [148,680,25,802,37,133,788,97,210,330]. Lift each arc u→v to (u,i)→(v,i XOR b) for both sheet indices. Fix nine spanning-tree signs to zero, leaving 2^26 assignments. For each of the seven heavy quotient arcs test deletion of one lifted arc, not both; sheet exchange transfers the witness to its mate.",
    "progress_signal": "Seven simultaneous representative witnesses and all 211 deletion checks give an explicit sign vector worth certifying. The other 56 arcs have degree witnesses. Exhaustion excludes this signed-lift family only."
  },
  {
    "idea": "Search asymmetric k=4 two-half joins with five reverse matching arcs per half, starting at order 24 and then order 28.",
    "why": "Five is the first reverse count not rejected by the logged four-arc obstruction. Four matching interface arcs in each direction have automatic individual witnesses, leaving only 14 internal heavy arcs at order 24 or 16 at order 28.",
    "compute": "Give each half a vertices of each type P=(5,4), Q=(4,5), in (out,in) order, for a=6 or 7. Use five internal Q→P matching arcs and four P→Q interface arcs per direction. Each half then needs 4a−5 arcs in each same-type block and a+1 internal P→Q arcs. Enumerate heavy forests first; at a=6 try the proposed two alternating 12-vertex paths with half words A²B³A²B³A² and its complement. Fill the halves independently but require every internal heavy cut on the same joined graph.",
    "progress_signal": "Deleting the other three interface tails certifies each interface arc. A surviving joint filling must pass all 2,325 or 3,683 deletion sets, respectively. Failure of the two-path layout does not exclude other forests."
  },
  {
    "idea": "At order 17, insert a missing cell as the protected matching entry of a minimally 3-expanding matrix.",
    "why": "This starts with coexisting criticality witnesses and asks which survive a single insertion. It targets a different order from the 15-vertex leaf obstruction, although generating the base matrices is more expensive than the seed searches.",
    "compute": "Enumerate 17×17 binary matrices with eight degree-five and nine degree-four vertices on each shore, satisfying |N(U)|≥|U|+3 for 1≤|U|≤14 and losing expansion on deletion of any entry. Choose a missing low-low cell ab leaving exactly three entries between the other low vertices. For every old entry require a sole-entry rectangle of size sum 15 avoiding ab. Insert ab and require perfect matchings in both remaining 8×8 mixed blocks.",
    "progress_signal": "A survivor contracts to a graph with 15 heavy arcs and no (3,3) vertex. Verify all 154 deletion sets and extract per-arc cuts. Failure excludes this insertion family, not order 17."
  }
]
