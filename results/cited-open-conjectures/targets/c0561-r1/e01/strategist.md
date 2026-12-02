[
  {
    "idea": "At (n,d)=(10,4), look for two large coordinate sections that shatter different 4-sets. On V=[9], take antichains P,Q of triples and 4-sets. Use the family F={A∪{10}: A∈P} ∪ {V minus B: B∈Q}.",
    "why": "The sections are automatically incomparable across coordinate 10: an unmarked member has at least five elements of V, while a marked one has at most four. A 5-set containing 10 is shattered exactly when its other four coordinates are shattered by both P and Q. Yet a size-211 example must have a common 4-member: if P has p four-element members, they exclude at least 4p/6 triples by incidence counting, so |P|≤84+p/3. Applying this to both sections forces their 4-member counts to sum to more than C(9,4)=126.",
    "compute": "Pin [4] as a common member. For a small exact search, impose invariance under the cycle (5 6 7 8 9), leaving 46 membership orbits per section. Use Boolean optimization with containment exclusions. For each 4-set R require some trace missing from P or from Q on R; for each 5-set S⊆V require some trace missing from P ∪ {V minus B: B∈Q} on S. One representative per coordinate orbit suffices.",
    "progress_signal": "A feasible orbit-weighted size of 211 gives explicit P,Q; expand them and record a missing trace on each of the 252 five-sets. A certified upper bound of 210 rules out this cyclic gluing hypothesis, not arbitrary gluings."
  },
  {
    "idea": "At (11,4), search for a wide antichain inside a deformation of the radius-four Hamming ball. Preserve the VC bound while changing the inclusion order, then extract the largest antichain exactly.",
    "why": "The ball starts at width C(11,4)=330. Replacing a boundary word can move mass between ranks without increasing VC dimension. Flipping a fixed collection of coordinates in every word also preserves shattering but can change width. Thus the search need not guess which words belong to the final antichain.",
    "compute": "Start with all 562 masks of weight at most four. Propose replacing one mask by an absent Hamming neighbor; maintain the 32 trace counts on each five-set and accept only if every five-set still misses a trace. Run four seeded walks of up to 256 accepted moves, allowing width decreases. Every 16 moves, test the current family and eight fixed XOR reorientations. Compute width as 562 minus a maximum matching in the bipartite strict-inclusion graph, and recover a maximum antichain.",
    "progress_signal": "A matching of maximum size at most 231 means width at least 331. Return the extracted masks, check pairwise incomparability, and record one missing trace per five-set. A failed walk excludes only the hosts and orientations actually tested."
  },
  {
    "idea": "Test nonlinear rank profiles on three interchangeable blocks of m coordinates, for m=4,5,6 and m≤d≤floor((3m−2)/2). Allow members from any number of ranks.",
    "why": "Every (d+1)-set meets multiple blocks. A profile can therefore suppress one joint trace without suppressing its projections onto individual blocks. The potential gain is measurable: one selected count triple near the block centers represents many sets, while a missing trace may require deleting only low-multiplicity triples.",
    "compute": "Enumerate antichains of sorted count triples 0≤a≤b≤c≤m under componentwise order. Each selected triple represents all block permutations and has weight equal to its number of distinct permutations times C(m,a)C(m,b)C(m,c). For profiles heavier than C(3m,d), test every sorted block-count vector s of a (d+1)-set. A trace of counts t≤s occurs exactly when some permutation v of a selected triple satisfies t_i≤v_i≤t_i+m−s_i simultaneously in all three blocks.",
    "progress_signal": "A winning certificate consists of m,d, the selected triples, their exact weight sum, and one missing t for each s. If enumeration finishes without a winner, it proves the bound for every three-block-symmetric family at those parameters, not just for sampled profiles."
  }
]
