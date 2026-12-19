[
  {
    "idea": "Eliminate even orders as the location of a first counterexample, without assuming periodicity.",
    "why": "This replaces every proposed order-26 search with one reduction. It also removes the order-30 one-point swaps, using the reported order-15 bounds.",
    "compute": "Let α(D) be the omission optimum. It also equals the largest binary code whose pairwise XOR supports fit translates of D: coordinate down-compression preserves that condition and cardinality, and in a downset (X−Y)△Y=X∪Y. For fibers of Z/(2m)→Z/m, let P be the occupied fibers and C the full fibers of D. The parity image of a code has size at most α(P). Within one parity class, one representative bit per fiber determines the word; a changed representative means both bits changed, so the class has size at most α(C). Thus α(D)≤α(P)α(C). For a rank certificate, lift quotient labels u_i,v_i for P,C to (u_i,0),(u_i,v_i) on the two sheets.",
    "progress_signal": "Since |P|+|C|=|D|, any strict win yields a strict win at half the order. The reported order-13 certificates therefore settle all order-26 targets. No proposal supplies a counterexample; the evidence favors the bound."
  },
  {
    "idea": "Close all three deficient-label targets at order 31 by changing the labels instead of searching anchor splits.",
    "why": "Each target admits a full-rank cyclic certificate. Only the unshifted host needs elimination because translation acts invertibly on the labels.",
    "compute": "For D={0,1,2,4,5,6,7,8,10,14} and D={0,1,2,3,4,5,6,10,13,14}, use x^i modulo q=(x^5+x²+1)(x^5+x³+1) over F₂; q divides x^31−1. For the first D, after removing the unit-column pivots, columns 10 and 14 project to x³ and x⁹. For the second, columns 10,13,14 project to x⁷+x⁸, x⁷+x⁸+x⁹, x⁷+x⁹. For D={0,4,5,6,10,15,16,21,25,26}, put t_i=x^i mod (x^5+x²+1) and use (t_i,t_{5i}). Pivot the first block at 0,4,5,6,21. The remaining second-block columns at 10,15,16,25,26 are 11,27,28,13,15 in binary coefficient notation; they have rank five.",
    "progress_signal": "All three host ranks are ten. Distinct compatible omissions have different column XORs, and one host attains 1,024, so each unrestricted optimum is exactly 1,024."
  },
  {
    "idea": "Prioritize the five-column parity-kernel search at order 33; the related four-column target already has a kernel certificate.",
    "why": "For row sets {0,1,2},{0,1},{1,2},{0,1},{0} in columns 0 through 4 of Z/11×Z/3, a 1,025-word agreement code needs 33 words of one column-parity vector. This gives a small necessary test before unrestricted optimization.",
    "compute": "For the five-column target, enumerate K, the union over hosts of their even-in-every-column words: at most 33·32 incidences. Join z,w when z△w lies in K and test for a 33-clique through zero. For the four-column target with full columns 1,3 and pairs missing different rows at 0,5, use three-bit labels w_{2i mod 11}=(1,2,4,1,2,4,3,6,7,5,6)_i. In this displayed sequence every pair at i,i+1 forms a basis with either i+2 or i+5. Encode the three nonzero even row pairs by the three nonzero two-bit vectors, and label an even word by summing their tensor products with w_j. In each host the two full columns give four independent bits; modulo their span the two partial columns give the two distinct row-pair vectors, hence two more independent bits.",
    "progress_signal": "The four-column case has at most 16 parity vectors by the reported order-11 bound, and at most 64 words per vector by the six-bit certificate: exact cap 1,024. In the five-column case a kernel cap of 32 likewise settles the target. A 33-clique alone is not a win: extend to 1,025 pairwise-compatible words, down-compress, and certify the resulting omissions."
  },
  {
    "idea": "Close the one-doubled-fiber target at order 33 by counting projected supports, without a clique search.",
    "why": "For D={0,1,2,3,4,5,6,8,9,11}, the proposed forced-singleton argument gives more than an anchor: one tripled singleton cannot compensate for the empty support, and two tripled singletons exclude too many large supports.",
    "compute": "In a putative winning downset no omission doubles a fiber, since that pair has a unique host. Two lifts of one support can differ in only one fiber. Three distinct lifts therefore vary in the same fiber; the three row pairs force distinct hosts disjoint outside that fiber. Thus only singleton supports can have three lifts, and no larger support touches a tripled fiber. There are at most 512 projected supports by the quotient interval bound. If k≤1 singletons are tripled, the count is at most 2·512+k−1, since the empty support has one lift. If k≥2, fix two tripled fibers q,r. Apart from their singletons, supports use the other nine positions. The nine-set cannot coexist with q. An eight-set missing p among the nine can coexist with both q and r only if {p,q} and {p,r} are edges of the cycle of translated quotient complements {7,10}+t. Two distinct vertices have at most one common neighbor.",
    "progress_signal": "For k≥2 there are at most 2+2⁹−1−8=505 supports, hence at most 2·505+k−1≤1,020 omissions. Neither case permits a strict win, so the unrestricted optimum is 1,024."
  },
  {
    "idea": "Run the unrestricted reflection-orbit search at n=37, D=±{2,3,4,5,13}.",
    "why": "This tests an entire odd-order target with overlap six. Reflection reduces the exact problem without imposing reflection symmetry on a potential winner.",
    "compute": "Try a ten-bit host-basis certificate first. Otherwise deduplicate omissions from the 37·1,024 host-subset incidences, discard omissions in fewer than three hosts, and weight each full mask M by its omission count. Pair M with −M. For two orbit representatives P,Q, tabulate which relative signs give nonempty intersection. No allowed sign forbids joint selection; one allowed sign forces an XOR constraint on orientations. Permit both orientations of an orbit only when they intersect and both work against every other selected orientation. Count fixed masks once.",
    "progress_signal": "An exact oriented-mask optimum at most 1,024 settles D. Above 1,024, retain B=G−D, the maximal omissions, a common shift for every generator pair including self-pairs, and the exact size of their downward closure."
  },
  {
    "idea": "Optimize three host cubes by branching on one and completing the other two by matching.",
    "why": "At n=29, D={0,1,2,3,8,9,10,16,17,24}, the cubes at shifts 0,1,8 contain only 2,768 distinct omissions. All 29 shifts remain available as pair witnesses. This is cheaper than an unrestricted search, though a negative result is narrower.",
    "compute": "Assign each omission to its first containing cube. Branch on full-mask classes in the third part, taking all words of each chosen class. Delete words in the first two parts incompatible with the selection E. Between the surviving parts L,R put an edge exactly when no host covers the union. For fixed E the optimum is |E|+|L|+|R| minus the maximum matching size. The same completion works for the order-35 target with columns Z/7, {0,1,3}, −{0,1,3}: use two host cubes and an internally compatible exception pool consisting of words in at least three of five distinguished hosts.",
    "progress_signal": "Recover the family from a minimum vertex cover. The pass marks are 1,025 at order 29 and 8,193 at order 35. A lower optimum excludes only the specified pool and completion, not the target."
  },
  {
    "idea": "Test the two-spacing order-33 fiber family unrestricted, reducing eleven parameters to six.",
    "why": "The full Z/11 column and the two partial columns {0,1}, {s,s+2} define a different target from the logged order-35 example. The differing spacings obstruct one shared rank-two labeling, but do not rule out a general certificate.",
    "compute": "Use s=0,…,5: row reflection r↦1−r identifies s with −1−s mod 11. Try a 15-bit host-basis certificate first. On failure enumerate 33·2¹⁵=1,081,344 incidences per parameter. Deduplicate omissions before weighting masks, require the same row shift in every column, discard masks in fewer than three hosts, and solve the maximum-weight pairwise-intersecting mask problem.",
    "progress_signal": "A certified optimum below 32,769 after filtering rules out a strict win for that parameter. At or above 32,769, expand the masks and certify the generator unions; failure of a labeling alone is not evidence of a win."
  },
  {
    "idea": "Test trace-dependent cores at n=29, d=11, rather than retrying the excluded common-core construction.",
    "why": "For Q={0,…,6} and D={0,…,8}∪{a,b}, a block may omit a Fano line of Q depending on its outside trace. Two such blocks need not force a host containing all of Q.",
    "compute": "Start with (a,b)=(10,11), then use inequivalent noninterval targets with 9≤a<b≤28. Require the anchor Q. For each outside trace Y compatible with Q allow blocks (Y,A), where A=Q or Q minus a line i+{0,1,3} mod 7. Select blocks only if their maximal unions fit a host, including self-pairs. Score each Y by the number of distinct subsets of Q covered by its selected blocks, using 128 membership checks rather than adding overlapping block sizes.",
    "progress_signal": "At least 2,049 distinct omissions, the selected blocks, and one witnessing shift per block pair certify a win. A smaller score excludes only this block construction."
  },
  {
    "idea": "Leave variable-direction rank-five packing as a lower-priority exact search.",
    "why": "At n=29, D={0,…,4,10,…,14}, allowing the pair-flip direction to vary between blocks is not the excluded common-direction packing. It is less promising than unrestricted mask optimization because it requires a very particular decomposition of the winner.",
    "compute": "Let U be the union of all host cubes. Normalize one block through zero and enumerate cosets a+V contained in U, with V generated by either translated alternating matching of the ten cyclically ordered host points. Allow one singleton. Two blocks a+V,b+W are disjoint and cross-compatible exactly when a+b is outside V+W and a+b+V+W is contained in U, using binary addition.",
    "progress_signal": "Only 32 disjoint ordinary blocks plus a compatible extra word reach 1,025. Down-compress those words and certify the maximal omission unions. Failure to find the packing does not settle D."
  }
]
