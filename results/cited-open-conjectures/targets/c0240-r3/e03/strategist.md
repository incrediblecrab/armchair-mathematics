[
  {
    "idea": "Look for a family closed under every rotation in Z_17 or Z_19. A strict excess could come from several complete orbits of holes that are compatible with one another, even though no fixed translate covers them all.",
    "why": "The reported evidence favors the bound through n=16. The symmetry here is imposed on the family, not just used to identify equivalent choices of B. At prime order p, every nonempty proper hole orbit contributes exactly p members, so the search has a sharp integer target.",
    "compute": "For p in {17,19}, enumerate affine representatives of D of sizes 7, 8 and 9; set B=Z_p minus D. Obtain candidate hole-orbit representatives H from subsets of D and compute C(H)={t:H is contained in D+t}. Keep H only if C(H)-C(H)=Z_p. Join H and K exactly when C(H)-C(K)=Z_p: this tests compatibility for every relative rotation, not just for the representatives. Find a clique of r orbits with 1+pr>2^|D|, counting the empty hole once.",
    "progress_signal": "For p=19 and |D|=8, 14 nonempty orbits suffice and 13 do not. A certificate consists of D and the 14 representatives: replaying all difference tests certifies 267 members against 256. A smaller exact maximum rules out only rotation-invariant families for that D."
  },
  {
    "idea": "Make every edge of K5 available within each fibre of Z_4 × Z_5, then test whether the same global shift can serve enough pairs across all four fibres.",
    "why": "Put a pair in each fibre of D, using both cyclic distances 1 and 2. Across translates, a fixed fibre sees all ten pairs of Z_5. Locally, the empty hole and five singleton holes give six choices against the four subsets of a fixed pair. The potential gain is real locally; synchronizing the witnesses is the obstacle. Fibre counts cannot detect it because they forget which singleton was chosen.",
    "compute": "Use D_i={a_i,a_i+e_i} modulo 5, with e=(1,1,2,2) or (1,2,1,2). Start with a=(0,0,u,v) for (u,v) in {(0,0),(0,1),(1,3)}. For each instance enumerate the 6^4 holes having at most one point per fibre. For each hole H store the 20-bit mask of shifts t with H contained in D+t. Discard empty masks, group equal masks with their multiplicities, and test for pairwise intersecting masks of total weight at least 257. No symmetry of the selected family is required.",
    "progress_signal": "A selection of weight 257 beats 2^8=256. Save e, a and the selected masks; regenerating the 1,296 holes verifies both multiplicities and common shifts. The CRT map x↦(x mod 4,x mod 5) gives the explicit object in Z_20."
  },
  {
    "idea": "Test weighted thresholds on individual residues: allow holes H with total weight w(H)≤R, choosing weights that favor several overlapping translates rather than one fixed copy.",
    "why": "This has an exact obstruction test independent of clique search. Two allowed holes are incompatible precisely when their union meets every translate of B. Thus the first failing budget is the least cost of splitting a transversal of the translates into two parts, where cost is the heavier part. Only inclusion-minimal transversals need testing.",
    "compute": "Start in Z_19 with B={0,1,2,5,6,9,10,14}. Enumerate its minimal transversals T once. Take the six nonzero shifts with largest |B∩(B+s)|, breaking ties by residue. For distinct s,t among them test w(i)=1+a·1_B(i)+b·1_(B+s)(i)+c·1_(B+t)(i), with a,b,c in {1,3,7}. For each weight vector use subset-sum on each T to compute L=min_T min_{A⊆T} max(w(A),w(T minus A)). The largest valid budget is L−1. Count all holes of weight at most L−1 by integer knapsack.",
    "progress_signal": "The target is 2,049 holes against the canonical 2^11=2,048. Save w, L and the exact count. The transversal calculation certifies every pair, while a minimizing split supplies an explicit incompatible pair at budget L, verifying the cutoff itself."
  }
]
