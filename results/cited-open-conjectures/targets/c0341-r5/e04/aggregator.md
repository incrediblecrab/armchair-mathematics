[
  {
    "idea": "Open a 16-face in a k=3 nested quadrangle and insert two paths of opposite parity.",
    "why": "This is the cheapest direct test: the seed has uniform margin −1, and the surgery adds three vertices. A gain of at most one in the independence number gives margin at least +1.",
    "compute": "For depths t=1,…,8, delete an edge shared by two facial 9-cycles whose intersection is exactly that edge. In the resulting face insert noncrossing paths of lengths 2 and 3 on distinct endpoint pairs {p,q} and {r,s}. Reject odd girth below 9. Over independent sets J of the edge-deleted seed, maximize |J| + 1[J misses p and q] + 1 − 1[r and s are both in J]. This is the exact new independence number A.",
    "progress_signal": "The new order is 7t+12. An edge, two endpoint pairs and A≤3t+5 certify a violation with unit weights; a larger A rules out only those weights."
  },
  {
    "idea": "Add cofacial chords to the weighted 17-vertex prism, then repair short odd cycles at minimum weight cost.",
    "why": "Only 16 vertices have positive weight, so maximum-set screening is cheap. Chords that destroy every weight-7 independent set buy a repair budget of five; repairs incident to the zero-weight vertex cost nothing.",
    "compute": "Use lengths (3,3,3,3,2,2,1,1,2) on (01,02,03,12,14,25,34,35,45), with weight zero only inside path 45. Enumerate noncrossing chord sets and compute the resulting optimum A₀. Replace edge e by a path of length 1+2qₑ, with interior weights hₑ=min(wᵤ,wᵥ). Minimize C=Σqₑhₑ subject to |D|+2Σₑ∈D qₑ≥9 for every short odd cycle D; qₑ∈{0,1,2,3} suffices. The exact totals are W=16+2C and A=A₀+C: selecting both old endpoints forfeits interior weight hₑ, enough to pay for deleting the cheaper endpoint.",
    "progress_signal": "Discard chord sets with A₀=7 before solving the repair problem. A chord set and repair vector with 48−7A₀−C>0 are a certificate; for A₀=6 the cutoff is C≤5."
  },
  {
    "idea": "Compute two-terminal overlap ranges on small k=3 pieces, first for an amplifying substitution and then for a single nested-layer join.",
    "why": "A rational LP on one 17-vertex piece can decide an infinite substitution family. The same terminal statistics can screen pairs of individually colorable pieces without constructing every union.",
    "compute": "For each edge e=uv on the prism's 4-face, delete e and maximize joint mass β of u,v over independent-set masses totaling 7 with vertex marginals 3. In a k=2 nested seed with d−1 layers, replace the first edge of every odd layer path and of the final cap by this gadget. The d marks hit every odd cycle; gadget traversals have odd length ≥3 or even length ≥8, so the result has odd girth ≥9. Any target coloring would imply d−1≤dβ by deleting one endpoint per violated mark in each projected color class. For the separate join test, choose cofacial pairs a,b and c,d in two pieces, add a five-edge a–x path and edges xc,xd,bc,bd. Set Dᵤᵥ=3−joint mass. After the odd-girth check, feasibility is exactly min D𝚌𝚍≤min(1,max Dₐᵦ), with extrema computed in the respective pieces.",
    "progress_signal": "If β<1, take d=⌊1/(1−β)⌋+1. If β=1, skip all depths for that gadget: overlap 0 is also attainable, and the colorable ordinary three-edge replacement needs only overlaps in [0,1]. For either a deficit or a failed join test, extract integer weights on the explicit union and verify 3W>7A by conditioning on terminal selections."
  },
  {
    "idea": "Lift the exceptional W=66, A=29 mesh witness to k=4 by covering its 9-cycles with cheap edge subdivisions or planar vertex splits.",
    "why": "The seed already has k=4 margin +3. This reduces the first search to covers of total weight at most two, rather than a new fractional-coloring search over the mesh bank.",
    "compute": "Recover the explicit edge list and integer weights for mask 0x555617196d, regenerating the rotation-invariant masks if the orbit numbering is unavailable. Verify W=66 and A=29. Enumerate simple 9-cycles. A double subdivision of uv costs min(wᵤ,wᵥ) and covers cycles using uv; give both new vertices that weight. A split v→L–m–R costs wᵥ, gives all three vertices weight wᵥ, and covers cycles whose incident edges lie in opposite consecutive neighbor blocks. Use at most one split per vertex. Either operation of cost c increases W by 2c and A by exactly c.",
    "progress_signal": "A cover of cost c≤2 gives odd girth at least 11 and margin 3−c>0. Publish the edge list, weights and cover; a mask identifier or an unweighted cover alone is insufficient."
  },
  {
    "idea": "Unify the cut lifts, square edits and cap-length changes as a parity search on the nested-quadrangle core.",
    "why": "One minimum-length optimization per parity pattern settles every uniform-weight proposal of that parity. Unlike adding unchanged layers, this changes which core cycles are odd.",
    "compute": "Suppress the degree-two path interiors, retaining initial and final terminal edges, each uᵢxᵢ edge and the four joins per layer. Start at t=2,3 and k=2,3; prioritize the proposed k=2-to-3 cut patterns. For base lengths bₑ∈{1,2}, compute order N₀ and independence number A₀ by terminal-state dynamic programming. Minimize D=Σdₑ over nonnegative integers with Σₑ∈C(bₑ+2dₑ)≥2k+3 on every odd-base-length core cycle. Each double subdivision adds two vertices and exactly one to the independence number.",
    "progress_signal": "The best uniform margin for the entire pattern is kN₀−(2k+1)A₀−D. If it is nonpositive, pursue nonuniform weights only on coordinatewise minimal qualifying vectors, not just minimum-sum vectors. An exact fractional upper coloring on a minimal vector covers every vector above it by backtracking."
  },
  {
    "idea": "At k=2, search a 12-cycle seam that already forbids the alternating boundary law on both sides.",
    "why": "This avoids the shortcut that settled the six-cycle disks, yet the complete fractional interface has only 322 states. Failure of alternation is a starting condition, not evidence of a violation.",
    "compute": "Number the rim 0,…,11. Inside draw edge 0–3 and a length-3 path from 0 to 6; outside draw a length-3 path from 3 to 9. Add noncrossing diagonals on each side as paths of lengths 1–3. Reject any 3- or 5-cycle in the whole graph. Give independent rim subsets rational masses totaling 5 with marginal 2 at every vertex. For each added path impose joint endpoint mass h=0, h≥1 or h≤1 for lengths 1, 2 or 3 respectively. These constraints are jointly sufficient because the path interiors extend independently after denominator clearing.",
    "progress_signal": "Exact LP feasibility excludes the entire graph, not just one weighting. On infeasibility, recover integer weights and verify 2W>5A by maximizing over the 322 rim states with optimal path interiors."
  },
  {
    "idea": "Test simultaneous fractional trace compatibility across several disks, rather than adding the proposed near-tight piece weights.",
    "why": "The fixed summed-weight shortcut cannot win on the proposed prism/nested 9-rim fillings. In an optimal prism coloring scaled to mass 16, each rim edge is missed by mass 2, but traces of size below four have mass at most 1. Thus every size-four rim trace occurs in a piece optimum: it is determined by its unique missed edge. For a depth-t nested piece the corresponding masses are t+1 and at most t. A hub optimum can therefore attain size four on all the proposed rims simultaneously, since the total exceptional mass is below the hub mass. The full fractional trace laws can still disagree.",
    "compute": "Start with the 17-vertex prism or the depth-one nested scaffold as hub. Glue prism or nested disks to facial 9-cycles under dihedral identifications; then expand to qualifying subdivided cube or octahedron disks. Use one rational independent-set distribution per piece with marginals 3/7, matching every exact rim-trace probability to the same hub distribution. Gluing preserves odd girth: a disk excursion cannot beat the rim arc of its parity without forming an odd closed walk shorter than 9. For the four-tile variant, place one tile in each K₄ face with ports spaced three apart on its 9-rim; match each triple trace to a single distribution on the 16 corner subsets.",
    "progress_signal": "Look for infeasibility of the joint LP, not different preferred traces from independently chosen optima. Conditional sampling proves feasibility is an upper certificate. On failure, verify integer dual weights by maximizing over hub sets or corner subsets and adding each disk's best compatible interior weight."
  },
  {
    "idea": "Patch qualifying k=2 cube subdivisions with several three-port constraints.",
    "why": "The unpatched cubes are excluded, but a patch constrains the joint law of three old vertices. Each patch adds just one exact LP inequality, so simultaneous conflicts are inexpensive to screen.",
    "compute": "Use cube edge lengths 1–3 and odd girth at least 7. On a face choose consecutive c,b,d and another rim vertex a. Add a common neighbor x of c,d and a length-3 path from a to x. Use distinct face interiors and reject 3- and 5-cycles in the union. On independent sets of the unpatched graph use rational masses totaling 5 with marginals 2. Require mass at least 1 on sets missing all of a,c,d for each patch: b already guarantees two units outside c,d, and x needs at least one of its two units outside a.",
    "progress_signal": "Skip a patch when an existing length-1 or length-3 path from a to b lets x reuse b's colors. A jointly infeasible system warrants extracting full-graph weights and checking 2W>5A."
  },
  {
    "idea": "Restore one to three missing mesh edges asymmetrically as short paths at k=3.",
    "why": "Start with the exceptional weighted mask, where three independent-set computations per endpoint-pair choice suffice. Broaden to mixed path parities only afterward; the previous symmetric deletion search does not cover these extensions.",
    "compute": "For two length-2 restorations with endpoint pairs P,Q, give each new vertex weight 1. On the verified W=66,A=29 seed test A(H−P)≤28, A(H−Q)≤28 and A(H−(P∪Q))≤27 with the old weights. For the broader search use lengths 2–5 on missing edges in their mesh embedding. Check odd girth on the whole repair by parity-double-cover distances. On seed independent sets use rational masses totaling 7 with marginals 3, without rotation averaging. Joint endpoint mass h must satisfy 3−h≤s for length 2s or h≤s for length 2s+1.",
    "progress_signal": "Passing the three deletion tests and odd-girth check gives W=68,A=29 and margin +1. Otherwise, a failed fixed-weight screen is not an exclusion; the joint overlap LP is exact, and an infeasible repair should be certified by integer weights and path-conditioned maximization."
  },
  {
    "idea": "Search parity-minimal asymmetric subdivisions of the 12-vertex icosahedron at k=3.",
    "why": "This is a genuinely new core with only 4096 branch-membership states, but its 30-edge length search makes it costlier than the local edits. A prescribed 4-face retains a short even cycle.",
    "compute": "Fix one triangular face to lengths (1,1,2), require six odd-perimeter faces whose set is invariant under no threefold rotation, and search remaining lengths 1–10 modulo core automorphisms. Enforce length at least 9 on every odd core cycle, not just facial ones. For each coordinatewise minimal survivor, assign rational masses totaling 7 to branch subsets with marginal 3 at each branch. Impose 3−h≤s on even paths of length 2s and h≤s on odd paths of length 2s+1, where h is joint endpoint mass.",
    "progress_signal": "A feasible branch LP colors the subdivision and all same-parity extensions above it. For an infeasible vector, publish the lengths and integer weights, verifying 3W>7A over branch selections with exact path-interior optima; failure to map to C₇ is not a progress criterion."
  }
]
