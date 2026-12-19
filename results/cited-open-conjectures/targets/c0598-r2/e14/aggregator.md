[
  {
    "idea": "Finish the order-23 branch with internal maximum degree seven by gluing two rooted 15-vertex residuals along a seven-vertex core K.",
    "why": "This covers an entire open branch. For h of degree seven in H=G−N[g], the closed neighborhoods of g and h are disjoint. Once the two residuals are identified on K, only the 7×7 edges between A=N(g) and B=N(h) remain undecided.",
    "compute": "Enumerate cores with a nondismantlable component and connected P₆-free halves that resist two cops, skipping the excluded 5³ symmetry. Do not require a C₆ in K. In the one-empty-per-side C₆ slice, test only e=3–6. Pair halves modulo rooted automorphisms. Force ab if an edge xy of K has a seeing only x and b seeing only y. Filter matrix rows and columns by degree and by the one-entrance game from each side; then test all guard pairs. For this and later entries, certify unrestricted evasion by initializing W_m(C)=V−⋃_{c∈C}N[c] and deleting r whenever some legal C→D has N[r]∩W_m(D)=∅. Allow passes and coincident cops.",
    "progress_signal": "Count compatible matrices and distinct completions. A hit needs reconstructible adjacency, zero connected six-sets with degrees 1,1,2,2,2,2, and nonempty final W₃(C) for every opening C. Exhaustion closes this branch only; the log currently reports no counterexample."
  },
  {
    "idea": "Finish the companion internal-degree-six branch by splitting on whether h has a common neighbor with g.",
    "why": "A vertex h of degree six in H has at most one neighbor in N(g). The proposed shared-neighbor layout is therefore one of exactly two cases, both leaving eight vertices D outside the two closed neighborhoods.",
    "compute": "With shared neighbor w, use private neighbor sets A,B of size six. On D₀=D−N(w), every private neighbor missing w must see a union of components: a boundary edge uv otherwise gives h,w,g,a,u,v or its reverse-side counterpart. Opposite private neighbors missing w with different D₀ footprints must be adjacent. With no shared neighbor, use seven neighbors of g and six of h; do not impose the order-15 restrictions on G−N[h], which has order 16. In both cases enumerate cores with a nondismantlable component, apply rooted degree and entrance-game filters, and check completed graphs for P₆ and unrestricted three-cop evasion.",
    "progress_signal": "Report surviving rooted layouts separately for zero and one common neighbor. Exhausting both cases and the degree-seven search would settle k=6 through order 23, not in general."
  },
  {
    "idea": "Generate promising residuals cheaply for both rooted searches: try capacity-tight footprint tables and local edits of KG(6,2), using one shared residual catalogue.",
    "why": "A singleton entrance T={a} loses from (g,a,a): a neighbor q of a touching the robber’s component of H−N[a] must see it all, or a boundary edge rs gives the induced path g,z,a,q,r,s. Thus seven entrances need at least 14 incidences, but H has capacity only 105−2|E(H)|. In particular, 46 or more edges are impossible.",
    "compute": "At 45 edges try seven pairs or six pairs and a triple; at 44 edges allow total footprint size through 17. As a second generator, toggle red–blue edges in ternary colorings of KG(6,2), or replace two intersecting or disjoint pair-vertices with arbitrarily attached vertices. Canonicalize H across generators. Keep only open, connected, P₆-free, two-cop-resistant residuals with maximum degree six or seven. Before assembly, reject each footprint that loses the one-entrance game; enforce multiplicity at v at most 7−deg_H(v) and |T_z|+deg_A(z)≤6.",
    "progress_signal": "Count distinct residuals admitting seven simultaneously compatible entrances, not merely those resisting two cops. Feed each survivor once into the full path and W₃ checks."
  },
  {
    "idea": "Search partial reciprocal point–hyperplane assignments, starting in PG(3,3); use the two-plane-pair swap as a separate, smaller deletion search.",
    "why": "Reciprocity removes the induced-path search entirely: M_xy=a_x(y) has rank at most d, whereas an induced P_{d+2} gives a triangular minor of order d+1 with nonzero diagonal. The remaining difficulty is exactly the cop game.",
    "compute": "Assign distinct planes to 23–40 retained points for d=4, then try 32 points for d=5. Require a_x(y)=0 iff a_y(x)=0 for distinct retained points; join nonzero pairs. For d−1 independent cop normals the unique intersection point must be retained and unoccupied. A legal move between two such openings requires their forced robber positions to coincide or be adjacent. Separately, in d=4 swap two disjoint pairs of polar planes for B(x,y)=x₁y₃+x₂y₄+x₃y₁+x₄y₂, requiring both directed evaluations nonzero for adjacency. Keep the four moved rays and forbid retention of every induced P₆ meeting them; paths avoiding them are impossible by rank.",
    "progress_signal": "A connected reciprocal assignment surviving the forced-opening transitions merits the full W_{d−1} test. Export normalized coordinates and W; for a swap survivor also give the retained rays and exact zero P₆ count, since global reciprocity is not guaranteed there."
  },
  {
    "idea": "Use one translation-normalized solver for the two small direction-mask searches on the additive group F₃⁴.",
    "why": "Both have explicit seeds with robber escape margins, and their 65,536 and 13,568 masks are inexpensive to screen before any full game computation.",
    "compute": "At k=6 identify the group with M₂(F₃) and take unions of nonzero orbits under negation and conjugation by U=[[1,1],[0,1]]. At k=7 use F₃⁵/⟨11111⟩, keep the coordinate directions, and take each remaining rotation orbit whole or empty except for at most one arbitrary orbit. Keep spanning step sets. Extend induced paths from zero: every consecutive sum of two or more steps must lie outside S∪{0}. On path-free masks first test whether m=k−3 translated cop neighborhoods can cover N[0] from nonzero offsets; if they can, run translation-normalized W_m rather than treating local coverage as a cop win.",
    "progress_signal": "Count connected path-free masks first. A positive mask needs a zero path count and either exhaustive local noncoverage or a winning robber region covering every opening."
  },
  {
    "idea": "Delete and Seidel-switch KG(7,3) jointly, rather than testing another switch of the full graph.",
    "why": "Deletion can destroy the cut-independent path obstruction. The useful range is 23–32 retained triples once the two-deletion exclusion is replayed.",
    "compute": "Give each triple of [7] one of three states: deleted or retained on either shore. Adjacency is disjointness XOR shore inequality. Verify the cut-only obstruction on the triples outside {123,124,156,456}; the omitted pairs realize intersection sizes 0, 1 and 2, so any two deletions miss a relabeled obstruction. Forbid each six-vertex shore pattern inducing P₆ only when all six vertices survive. Require connectivity and a safe start for every retained cop triple; quotient by label permutations and shore exchange.",
    "progress_signal": "A surviving 35-state word is directly reconstructible. Independently count its induced P₆s and compute W₃; safe starts alone do not certify evasion."
  },
  {
    "idea": "Test mixed matching/full-block lifts of the 21-vertex hexagon seed, rather than repeating pure signed covers.",
    "why": "Base two-cop evasion lifts, so the target is to defeat one additional cop. The analogous Kneser lifts are less promising for a structural reason: the six pairs of any K₂,₃ on the labels induce a base C₆, forcing uniform full-versus-matching type around it. Single-label replacements propagate that type to every base edge.",
    "compute": "Use a hexagon, S₀=C₅, S₁=C₆, S₂ an independent pair, and an independent hub pair. Join each Sᵢ completely to hexagon vertices i,i+3 and to both hubs. Double each vertex independently and choose straight, crossed or full blocks on the 13 edge orbits under the two S-cycle rotations and the hexagon half-turn swapping both independent pairs. Among 3¹³ masks reject mixed-type base C₆s and odd-sign all-matching base squares or hexagons. Test connected survivors for P₆, including paths using both sheets of one base vertex.",
    "progress_signal": "Count mixed masks surviving the cycle tests and exact path test. Only a mask with a verified W₃ covering every opening improves the base lower bound enough."
  },
  {
    "idea": "At k=7, screen the cyclic 114-vertex projective-plane chord family by its two independent four-translate tests.",
    "why": "There are only 1,024 masks per side. Two one-sided noncoverage certificates can prove unrestricted four-cop evasion without constructing the large game table.",
    "compute": "On Z/57 join p_i to ℓ_j when j−i∈D={0,1,3,13,32,36,43,52}; select point and line chord differences independently by orbits under negation and multiplication by seven. Check whether four translates of {0}∪S_line cover D, and similarly for {0}∪S_point and −D. Prioritize pairs where neither cover exists: another point threatens only one incident line, and each singleton threat fits in a translate. This gives both a safe opening and a safe crossing after every cop move. Count induced P₇s from p₀ and ℓ₀, which represent all starts.",
    "progress_signal": "Two masks, two exhaustive noncoverage tables and zero induced P₇s suffice. A successful translate cover defeats only this shortcut; a path-free pair with a cover still needs W₄."
  },
  {
    "idea": "At k=7, add label-sensitive chords to the flip graph on the 105 perfect matchings of {∞}∪Z/7.",
    "why": "Only 2¹⁴ masks are needed to distinguish chords that the previous cycle-type search treated identically. Path screening is cheap relative to solving a four-cop game on 105 vertices.",
    "compute": "Keep all (4,2,2) pairs, counting common edges as doubled 2-cycles. Key (6,2) chords by the common edge, (4,4) chords by the unordered cycle supports, and (8) chords by the unordered alternating bipartition. Modulo translation these give 4+5+5 independent bits. Search for induced P₇s in the edited adjacency, then test domination and W₄ on path-free survivors.",
    "progress_signal": "A path-free mask without a dominating four-set earns the game computation. Publish the mask, exact path count and winning robber table for any hit."
  },
  {
    "idea": "At k=7, combine partial flag contraction in PG(2,5) with point-side and line-side chords.",
    "why": "The logged contraction-only exclusions do not apply after chording, and the proposed family has just 65,536 masks on 47-vertex quotients.",
    "compute": "On Z/31 use incidence i−j∈{0,1,3,8,12,18}. Put T={0,±1,…,±7}. For each M⊆(Z/31)−T, complete the original neighborhoods of P_i and L_{−i} for i∈M, then contract P_tL_t for t∈T, removing loops and duplicate edges. Enumerate induced paths in the quotient and run W₄ only on P₇-free survivors.",
    "progress_signal": "A zero P₇ count distinguishes a survivor from the earlier contraction results. The mask and quotient adjacency must also support evasion from every four-cop opening."
  }
]
