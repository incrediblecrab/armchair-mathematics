[
  {
    "idea": "Search backward from 17 omission patterns on seven marks, starting with ten-point hosts at composite orders 25–40.",
    "why": "The family size is already sufficient; only cyclic realizability is open. Prime orders can be skipped: with Q the d−4 free coordinates and T the shifts whose hosts contain Q, each of the seven marks must occur in at least three such hosts. Each host has only four places beyond Q, so 4|T|≥21. But Q−T⊆D, and at prime order Cauchy–Davenport gives |T|≤5.",
    "compute": "Enumerate nine-edge graphs on seven marks up to isomorphism. Two disjoint edges have a four-point union R₀ that forces D=Q∪R₀ after translation. For every other disjoint-edge union R, test D+h=Q∪R using only solutions of d·h≡sum(R)−sum(R₀) mod n. Finally test Q∪P∪P′ against all hosts for every pair of maximal patterns: edges and isolated singletons, including self-pairs.",
    "progress_signal": "A complete shift table certifies exactly 17·2^(d−4) omissions, or 1,088 against 1,024 at d=10. A missing shift rejects the placement."
  },
  {
    "idea": "Optimize the half-threshold construction on four, six, or eight distinguished hosts by weighted bipartite matching.",
    "why": "For each choice of hosts this gives an exact optimum without a general clique search. It dominates choosing the heavier side of each tie: two omissions with complementary distinguished masks may still share an unselected host.",
    "compute": "Start at n=25 with ten-point D having cyclic run lengths 4,3,2,1 and positive gaps. For 2r distinguished shifts, deduplicate omissions and weight each full host mask by multiplicity. Keep masks meeting at least r distinguished shifts. Conflicts occur only between complementary distinguished r-masks. For each such pair, join full masks that are disjoint and subtract a minimum weighted vertex-cover cost from the eligible weight.",
    "progress_signal": "A remaining weight of at least 1,025 wins. The retained full masks give the exact count and a common shift for every pair; a lower optimum rules out that distinguished-host choice."
  },
  {
    "idea": "Solve three-host covers exactly, starting with the three-shift fiber anchor in Z/27.",
    "why": "Three is the first cover size not excluded by the log. An omission with exactly three hosts makes the search exhaustive for families containing that anchor, without requiring the family to share its symmetry.",
    "compute": "Use D={0,1,4,7,9,10,12,18,21,22} and anchor {0,9,18}. Its three hosts give 2,888 distinct candidate omissions. Drop omissions in fewer than three hosts, group by full host mask, and assign each mask to its first anchor host. Enumerate selections in the smallest part. Delete their conflicts from the other two parts, then complete optimally by weighted bipartite vertex cover. Reuse this solver on three-host covers of ten-point four-run targets with lengths 3,3,2,2, screening for binary or transfer upper certificates first.",
    "progress_signal": "Selected weight plus optimal completion weight of at least 1,025 yields the family and its pair witnesses. An optimum at most 1,024 excludes the entire tested cover, not just shift-invariant selections."
  },
  {
    "idea": "Solve the single changed pair-distance target in Z/35 by exact host-mask weights.",
    "why": "This is one nonperiodic target with a twelve-point overlap. The row-by-row two-bit certificate fails, while all omissions can be generated from just 35·2^14 host-subset incidences before deduplication.",
    "compute": "Use Z/7×Z/5 with D_i={0,1} except D₀={0,2}. Write X_j for the occupied rows of omission X in column j. Shift (u,v) is a host for X exactly when X is empty outside columns v,v+1,v+2, u is absent from X_(v+1), and X_(v+2)⊆{u}. Deduplicate X before summing weights of equal masks. Discard masks of size below three and maximize the weight of pairwise-intersecting masks.",
    "progress_signal": "Weight at least 16,385 certifies a win, with any shared mask entry witnessing the pair. An exact optimum below that threshold rules out this D entirely."
  },
  {
    "idea": "Pack whole binary cosets in the agreement formulation, testing structured parity spaces before searching arbitrary subspaces.",
    "why": "One quotient test covers the parity and general coset proposals. For a fixed rank-k space, at most n·2^(d−k) cosets can survive bucketing, and compatibility depends only on the XOR of their labels.",
    "compute": "Start at n=29,31 with K the even subsets of {0,1,2,3,4} and D={0,1,2,3,5,6,7,8,r,s}, 9≤r<s<n. Skip targets with binary or transfer upper certificates. Form Δ as the union of the power sets of all hosts. Mark a K-coset good iff every word belongs to Δ. Require K itself good, normalize one selected label to zero, and search for 65 labels whose pairwise XORs are good. The same test needs only nine labels for rank seven at d=10.",
    "progress_signal": "65 rank-four cosets give 1,040 agreement words. Down-compress toward omissions, verify the unchanged count, and record a host for the union of every pair of maximal omissions, including self-pairs. The quotient clique alone is not the final certificate."
  },
  {
    "idea": "Test three sparse agreement traces with an incompatible-triple partition before attempting clique optimization.",
    "why": "Each trace choice has only 3,072 words at d=10. One pair of masks can certify the 1,024 upper bound for the whole choice, leaving only failed partition tests for the expensive search.",
    "compute": "At n=25 use a ten-point D with overlap at least six and traces 0,u,v on B, with u,v distinct nonempty sets of size at most two. Tabulate L_t={z⊆D : t∪z lies in a host}. If a∉L_u, b∉L_v and a XOR b∉L_(u XOR v) for some a,b⊆D, the triples (0,x),(u,x XOR a),(v,x XOR b) partition the words into incompatible triples. Otherwise optimize exactly, joining (r,x),(s,y) when x XOR y belongs to L_(r XOR s).",
    "progress_signal": "A partition rejects the traces outright. A clique of at least 1,025 is actionable only after compression, exact closure counting, and a witnessing translate in every minimal-generator intersection, including self-pairs."
  },
  {
    "idea": "Match a coordinate star against an XOR-shifted five-host majority family.",
    "why": "This is a low-cost agreement search distinct from an ordinary omission trade: shifted words need not themselves lie in a host. Only conflicts between the two branches require optimization.",
    "compute": "In Z/25 take D={0,…,10} minus {5}, A the power set of D, and M the omissions in at least three of D−2,D−1,D,D+1,D+2. For z outside D of size at most three, put C={z XOR X : X∈M}. Join x∈A minus C to y∈C minus A iff x XOR y lies in no host. The exact best agreement family in the union has size |A∪C| minus the maximum matching size.",
    "progress_signal": "A value at least 1,025 yields explicit words from the complement of a minimum vertex cover. Down-compress and certify all maximal omission pairs by host shifts; a nonpositive gain excludes only the tested switch."
  }
]
