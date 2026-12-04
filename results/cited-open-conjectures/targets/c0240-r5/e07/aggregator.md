[
  {
    "idea": "Close the even-modulus gaps by folding opposite pairs. No counterexample is established; on the reported results, the least possible counterexample has odd modulus at least 31.",
    "why": "Let M_m(A) be the maximum family size. For B in Z/(2m), let P and Q be the residues modulo m occupied by at least one and by both lifts, respectively. Then M_{2m}(B) ≤ M_m(P)M_m(Q), and |P|+|Q|=|B|. Thus equality with the star at m implies equality at 2m.",
    "compute": "Encode a set by its first-lift bits x and its fibrewise XOR mask p. The zero sets of the occurring p are Q-translate-intersecting: a shared witness fills both lifts on Q+t. For fixed p, two x strings agree on P+t, since agreement on either lift forces agreement on both. Upward coordinate compression preserves this agreement property: if a moved zero faces a retained zero, the retained string had a one-counterpart before compression, giving a witness avoiding that coordinate. In the resulting upset, change the common zeros of a pair to ones in just one member; its agreement with the other is now exactly the original intersection. Thus there are at most M_m(Q) masks and M_m(P) strings per mask. For a rank certificate at 26 or 28, quotient basis labels u_i,v_i for P,Q lift to (u_i,0),(u_i,v_i): summing doubled columns gives the v-basis, and the remaining columns project to the u-basis.",
    "progress_signal": "The star attains the product bound whenever both quotient bounds are stars. Iteration settles every modulus whose odd part is at most 29, using the log's reported results. Drop all proposed counterexample searches at 26 and 28."
  },
  {
    "idea": "Search the eight-hole targets in Z/11 × Z/3 first, using vertical orbits for a cheap exact test.",
    "why": "One full fibre, two double fibres and one singleton give only 33·256 omission visits per target before deduplication. Unlike a prescribed witness rule, the orbit test lets each pair and relative rotation use a different covering shift.",
    "compute": "Enumerate inequivalent placements and phases of the four fibres. For each distinct omission X contained in some D+t, count its signature R={t:X⊆D+t}. Apply the exact minimum-witness tail filter first. For V={0}×Z/3, retain a signature orbit only if V⊆R−R; join representatives R,Q only if V⊆R−Q. Weight each orbit by the total multiplicity of its distinct signatures and maximize clique weight. For small survivors, remove the invariance restriction and optimize the individual signatures.",
    "progress_signal": "Weight at least 257 beats the 256-member star. Expand the clique, list its maximal omissions and a covering shift for each pair. A bound of 256 from the orbit graph alone excludes only vertical-invariant families."
  },
  {
    "idea": "Run the unrestricted omission search for the reflected Fano layer at n=35.",
    "why": "Take L={0,1,3}, L'={0,2,3} and D=(L×{1,2,3,4})∪(L'×{0}) in Z/7 × Z/5. This target passes a genuine tail test: an omission in D avoiding (2,0) and using at most two of the four points over 1 has at least three vertical covering shifts. Hence τ₃≥11/32>1/3.",
    "compute": "With B=G∖D, enumerate submasks of all D+t, at most 35·32,768 visits. Deduplicate omissions, weight exact covering-shift signatures by multiplicity, and maximize the weight of pairwise-intersecting signatures. Try a global binary basis in parallel with the combinatorial test; failure of a common layer labelling does not rule one out.",
    "progress_signal": "A clique of weight at least 32,769 gives a counterexample after checking its downward closure and pairwise covering shifts. An unrestricted upper bound of 32,768 settles this target."
  },
  {
    "idea": "At n=31, test two-star exchanges with small trace graphs rather than optimizing the full cube.",
    "why": "This is inexpensive per pair and gives an exact optimum, not a relaxed gain. Prioritize A=B and A'=B+t with 1≤d=|A∖A'|≤8 and a third translate inside A∪A'; without a third translate the log's matching already suffices.",
    "compute": "Put K=A∩A', P=A∖A', Q=A'∖A and U=A∪A'. Between proper subsets V of Q and W of P, put a conflict edge when K∪V∪W contains no translate of B. Compute the maximum Hall deficit δ=max_X(|X|−|N(X)|) by matching. Retain U, the left traces A∪V for V∈X, and the right traces A'∪W for W∉N(X), leaving outside bits free. Pairing complementary outside masks gives the matching upper bound as well.",
    "progress_signal": "The exact optimum inside the two stars is 2^(31−|U|)(2^d+δ). A positive deficit supplies both the explicit family and its strict excess; zero eliminates this pair of stars only."
  },
  {
    "idea": "Perturb the two Fano ties at n=35 and split one virtual witness into a majority of three actual shifts.",
    "why": "The unsplit ties provide exact baselines. The split uses nine shifts and preserves compatibility: two outer lines meet, and if they meet at the split point, two majorities of the same three shifts also meet.",
    "compute": "In Z/7 × Z/5 let L={0,1,3}. Test one-point moves before two-point moves from either B₀=(Z/7∖(−L))×{0}, using lines x+L, or D₀=(Z/7×{1})∪(L×{0}), using lines x−L and B=G∖D. Replace shift (0,0) by a two-of-three rule on (0,0),u,v with distinct u,v outside the seven original shifts. For the nine marked shifts W, invert the 512 counts 2^(35−|⋃_{t∈J}(B+t)|), J⊆W, to get exact trace multiplicities. Sum only traces satisfying the split-line rule.",
    "progress_signal": "A winning mask, u,v and the accepted trace sum must exceed 2^31 in the four-point-target search or 1,024 in the ten-hole search. Reproducing an unsplit tie is not a win."
  },
  {
    "idea": "Merge the two n=33 minimum-triple pins into one exact branch-and-cut search.",
    "why": "Use (B,R)=({0,1,4,9,11},{0,11,22}) and ({0,1,5,10,12},{0,5,10}). In each case U=⋃_{t∈R}(B+t) has exactly signature R. Pinning U restricts candidates to signatures meeting R without requiring other pairs to intersect on R.",
    "compute": "Apply the log's tail and second-triple upper bounds before branching. Weight full signatures by multiplicity and discard those of size below three when testing for strict gain. For R={a,b,c}, branch on which signatures with trace {a} are selected; remove their conflict neighbours and all unselected signatures of that trace. Survivors containing both b,c are conflict-free. All remaining conflict edges cross the b-only versus c-only partition, so weighted bipartite minimum vertex cover gives the exact residual optimum.",
    "progress_signal": "Selected weight strictly above 2^28, with pairwise-intersecting full signatures, certifies a win. An upper bound at or below 2^28 rules out that pin, not every family for B."
  },
  {
    "idea": "Optimize an eight-witness rule at n=37 by branching only on accepted triples.",
    "why": "Once the triples are fixed, the remaining optimization has a closed form. This makes each completion cheap, although the search over marked shifts and triple collections is large.",
    "compute": "Take B={0,1,2,a,a+1}, 5≤a≤17, and eight shifts W containing 0. Compute exact trace weights by subset inversion of 2^(37−|⋃_{t∈J}(B+t)|). For each pairwise-intersecting collection T of realizable triples, accept T, every trace of size at least six, and every five-set whose complement is not in T. From each complementary pair of four-sets take the heavier eligible one, requiring it to meet every triple in T. Accept no smaller traces.",
    "progress_signal": "An accepted sum strictly above 2^32 gives an explicit certificate consisting of a, W, T and the four-set choices. A negative result applies only to this marked rule."
  },
  {
    "idea": "Reserve the larger phase-signature searches for n=35 and 39 until after the sparse omission tests.",
    "why": "They retain all actual witnesses, but counting full signatures is costlier. At 35 test B={(0,0),(0,1),(1,0),(1,2)} in Z/7 × Z/5. At 39 test B={(0,0),(0,1),(1,0),(3,1),(9,2)} in Z/13 × Z/3; its six-largest overlap sum is only 3/8, but its full sum is 29/16.",
    "compute": "Process one vertical fibre at a time. For each local subset, intersect the surviving shift mask with the shifts whose requirements in that fibre are met; add integer counts for identical masks. Group final signatures into vertical-rotation orbits with their exact multiplicities. For the vertical subgroup V, test V⊆R−Q for every selected pair of orbit representatives, including self-pairs, then maximize compatible orbit weight.",
    "progress_signal": "A compatible orbit list of weight above 2^31 at 35 or 2^34 at 39 is a counterexample. Failure rules out only rotation-invariant families for the tested target."
  }
]
