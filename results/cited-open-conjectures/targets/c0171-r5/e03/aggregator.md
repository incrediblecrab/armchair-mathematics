[
  {
    "idea": "Apply the combined degree and cycle-rank screen first: any counterexample must have maximum degree Δ≥5 and cycle rank c≥9.",
    "why": "No counterexample is certified. The evidence favors the inequality, and combining the proposals rules out even the proposed exhaustive rank-six search before generating any graphs.",
    "compute": "Put h=n−2rad, F=n−2R, t=#leaves, A_d=1−2/(√(2d)+2)−(2−√2)/√d and B_d=1−4/(√(2d)+2). A hit needs h<F≤U=A_Δ t+B_Δ(c−1). The induced path leaves h+1 outside vertices, at least max(0,t−2) of them leaves. Thus c≤(Δ−1)(h+1−max(0,t−2)), and h≥max(t,Δ)−2. For Δ≤4 these give F≤√2−1+3(3−2√2)(h+1)≤h when h≥2; otherwise c≤(h+1)²≤4. For 5≤c≤8 put M=max(t,Δ). Substitution into U gives the necessary inequality √2 x−2+32/(x+2)<9 at x=√(2M); the left side exceeds 9 at M=9 and increases thereafter. Hence M≤8.",
    "progress_signal": "The remaining rank check is finite and exact. Set J=max(t−2,Δ−2,ceil(c/(Δ−1))+max(0,t−2)−1), so h≥J. Over c=5..8, Δ=5..8, t=0..8, the maximum of U−J is 4A_5+7B_5−3<0, attained at (c,Δ,t)=(8,5,4)."
  },
  {
    "idea": "Optimize one private-leaf layer on nonperiodic, overlapping chord fans.",
    "why": "This is a low-cost search on each core: discard safe cores with gap at least one, then optimize only attachments that eliminate every old center. Adjacent supports need not have additive costs.",
    "compute": "For a surviving core H of radius r, set a_v=1/√d_v, b_v=1/√(d_v+1)−a_v and w_v=a_v+b_v+b_v·Σ_{u~v}a_u. Minimize L=Σ_v w_v x_v+Σ_{uv∈E}b_u b_v x_u x_v over binary supports, requiring Σ_{v:dist(c,v)=r}x_v≥1 for every center c. Inclusion-minimal covers suffice because each extra private leaf strictly raises R.",
    "progress_signal": "A cover gives radius exactly r+1. The decisive comparison is L<1−(R(H)−r), not merely L<1."
  },
  {
    "idea": "Vary distances at fixed index with signed double covers of stretched chorded cycles or irregular page cores; allow sparse rungs or asymmetric leaves.",
    "why": "At small base cycle rank, spanning-tree normalization makes signing enumeration inexpensive. It tests many different farthest-vertex patterns for one exact edge sum.",
    "compute": "Set tree-edge signs to zero and enumerate the remaining bits. For a rung set S put D_v=d_v+[v∈S]. Before adding leaves, every connected signing has R=2Σ_{uv∈E}1/√(D_uD_v)+Σ_{s∈S}1/D_s. Compute distances by BFS on (vertex,sheet), flipping the sheet on crossed edges or at a rung. Reject disconnected graphs. Test the bare lift first, then apply the private-leaf cover test to individual sheets; recompute final edge products for the selected supports.",
    "progress_signal": "A base edge list, subdivision lengths, bits, rungs and leaf sheets reconstruct a hit. Require the exact product sum to be below the minimum BFS eccentricity; a large distance to one opposite-sheet vertex does not suffice."
  },
  {
    "idea": "Search exhaustively by radius slack h=n−2rad, starting at h=3; use the same length solver for fixed-rank kernels starting at c=9.",
    "why": "This costs more than a targeted core search but can exclude an entire class without a subdivision-length cutoff. At h=3 only Δ=5 survives, and there are just four vertices outside the planted induced path.",
    "compute": "At fixed h, enumerate edges among the h+1 outsiders and their incidences to ordered path sites, marking both endpoints. At h=3 there are at most 22 marks. Alternatively, at fixed c enumerate kernels after suppressing degree-two vertices, bounding t and Δ by the first screen. Split every segment into direct versus subdivided; this fixes F exactly. Enforce simplicity. In the path search discard F≤h, then impose n=2r+h and rad=r by integer arithmetic. Encode interior vertices by segment and offset; distances are minima of finitely many endpoint routes and the direct same-segment route. In the kernel search use B=ceil(F)−1 and require every x to have some y with 2dist(x,y)≥n−B.",
    "progress_signal": "An infeasible result for every profile excludes that slack or rank at all lengths. A feasible length vector gives a graph to rebuild, with exact gap (n−2rad−F)/2."
  },
  {
    "idea": "Fuse peripheral supports into shared witnesses instead of restricting the search to private leaves.",
    "why": "A shared witness can lower R while raising the radius. Consequently, neither the private-leaf gap cutoff nor pruning to inclusion-minimal covers is valid here.",
    "compute": "Add independent vertices j with nonempty neighborhoods B_j of diameter at most two in the old core H. Old distances are unchanged. To target radius r+1, require each old center to have some B_j entirely at distance r, then check every new vertex by BFS as well. With D_v=d_v+#{j:v∈B_j}, compare Σ_{uv∈E(H)}1/√(D_uD_v)+Σ_j Σ_{v∈B_j}1/√(|B_j|D_v) exactly with the resulting radius.",
    "progress_signal": "Prioritize asymmetric support sets on low-gap cores. A negative attachment cost is useful only if the final edge sum is strictly below the certified radius."
  },
  {
    "idea": "Reduce pendant-arm and rooted-cap searches to one long arm and finitely many lengths per rooted core.",
    "why": "A smallest cyclic counterexample cannot have two pendant arms of length at least two: deleting both tips saves at least one in R and lowers radius by at most one. Sliding cuts between two long arms is therefore redundant.",
    "compute": "Attach a length-L arm at a in B, with L≥2, e=ecc_B(a) and D_v=d_B(v)+[v=a]. Then R=Σ_{uv∈E(B)}1/√(D_uD_v)+1/√(2D_a)+(L−2)/2+1/√2. For L≥e, the tip and a farthest old vertex force rad=ceil((L+e)/2), attained on the arm. Test only 2≤L≤max(2,e)+1, using BFS for L<e.",
    "progress_signal": "For a long arm choose L+e odd. The exact target for the rooted cap is Σ_{uv∈E(B)}1/√(D_uD_v)+1/√(2D_a)−e/2<3/2−1/√2."
  },
  {
    "idea": "Optimize edges under labels that certify the radius in advance.",
    "why": "This trades repeated metric searches for a minimum-cost degree-constrained subgraph problem. Selective edges and nonsingleton label groups go beyond the excluded complete joins and cube thinnings.",
    "compute": "One template uses C_{6a} with length-a arms at 0, 2a and 4a. Label vertices by distances to the three tips; retain a BFS tree from 0, allow copies attached to their original tree parent, and permit only edges changing each label coordinate by at most one. The tree certifies rad≤3a and the tip labels certify rad≥3a. Alternatively use nonempty groups of cube prefix labels and their complements, a unique top, and a mandatory upward parent per nontop vertex. Same-label or Hamming-one edges preserve the complementary-witness bound rad=d. For fixed parents and degrees D, minimize Σ_{uv selected}1/√(D_uD_v) exactly.",
    "progress_signal": "An optimum below the prescribed radius gives the graph directly. An optimum at or above it excludes the whole feasible edge class for that degree vector and mandatory tree."
  },
  {
    "idea": "Flip asymmetric equal-terminal-degree blocks around a ring, reusing one edge sum across all orientations.",
    "why": "This is a lower-priority metric search: flips are cheap to test, but repeated blocks can accumulate index faster than radius. A block-level bound avoids testing unpromising ring sizes.",
    "compute": "For a block with terminal distance q and diameter D, compute its edge sum W using doubled terminal degrees. Glue even k≥4 copies in a ring. Every orientation has R=kW, while a junction reaches every vertex within kq/2+D. If W>q/2, enumerate only k with k(W−q/2)<D. Use all-vertex BFS for each orientation up to ring symmetry.",
    "progress_signal": "Retain only a block, orientation word and k with exact radius greater than kW; an orientation-dependent radius change alone is not a hit."
  }
]
