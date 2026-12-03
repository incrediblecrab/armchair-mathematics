[
  {
    "idea": "A few carefully placed arms might raise the radius by one while costing less than the gap to the next integer. Test this without assuming the log’s degree-8 reduction.",
    "why": "One arm can supply a farthest vertex for several competing centers. The key question is whether a cheap set of arms covers every potential center simultaneously, not whether any one deletion looks favorable.",
    "compute": "Start with C_n, 11≤n≤18. At hubs 0 and j∈{1,⌊n/3⌋,⌊n/2⌋}, add chords to offsets 2 through a and 2 through b, with a,b∈{2,6,7}; try both relative orientations. For each block B and target q∈{rad(B)+1,rad(B)+2}, fix the location of an optional length-two arm. Enumerate inclusion-minimal sets of unit arms satisfying max_w(dist_B(c,w)+length(w))≥q for every block vertex c. Minimal sets suffice: adding a leaf strictly increases R, and for q≥3 a root’s distance witness lies outside its own arm. Do not filter by the degrees at arm boundaries.",
    "progress_signal": "Record the least exact R−q among covers. For a negative value, give the chords, arm locations, BFS eccentricities and edge counts by degree pair. For the closest miss, check which boundary-vertex deletions actually lower the radius; this tests the disputed reduction on a realized graph."
  },
  {
    "idea": "A rooted cap whose largest degree occurs in the last available distance layer might be cheaper than its path replacement. Test the saturation step and the original inequality separately.",
    "why": "A large terminal neighbor class suppresses weights on incoming edges, but its own edges must still be paid for. A finite graph with known edge multiplicities measures that tradeoff directly, without extrapolating the degree-growth induction past the last layer.",
    "compute": "Use a spine x,p₁,…,p_h with 2≤h≤6. Beside each p_i put a pool of size b_i∈{1,4,16,64}; join it to p_i, join consecutive pools completely, and join x to the first pool. Try the terminal pool both independent and complete. For ℓ∈{2,8,32,128,512}, attach ℓ leaves at x and compare R exactly with that of an h-edge path rooted at x with the same ℓ leaves. Also replace one outside leaf by an (h+1)-edge handle and test this graph directly. Its radius is exactly h+1: x attains it and two tips are 2h+1 apart. Pool multiplicities make expansion unnecessary.",
    "progress_signal": "Keep two separate minima: the cap-minus-path cost and the handled graph’s R−(h+1). A negative first value refutes only the compression step; a negative second value gives a counterexample specified by (h,b₁,…,b_h,ℓ,terminal type)."
  },
  {
    "idea": "A connected two-sheet cover might force every vertex far from its paired copy while keeping the Randić index fixed across all choices of sheet crossings.",
    "why": "For a base B, every lift has R=2R(B). A walk from one copy of v to the other projects to a closed walk using an odd number of crossed edges. This gives a way to force a radius lower bound at every vertex at once, independently of cap or arm reductions.",
    "compute": "Take a fixed-seed batch of 256 connected irregular bases on 12–32 vertices, with degrees drawn from {1,2,3,6,9} and cycle rank 2–9. Set q=⌊2R(B)⌋+1 exactly. Enumerate the at most 512 cycle-space vectors and collect the simple cycles shorter than q. Over GF(2), seek a signing that is even on all collected cycles but odd on some cycle. Such a signing gives a connected lift: every walk between paired copies has length at least q, since a shorter odd closed walk would contain a shorter odd simple cycle.",
    "progress_signal": "A surviving signing guarantees R<q≤rad. Output the base edge list and crossed edges, then certify the exact radius by BFS and the strict radical comparison by rational isolating bounds. Full short-cycle rank rules out only this paired-copy mechanism on that base. The existing evidence favors the inequality; none of these hypotheses is itself a counterexample."
  }
]
