{
  "action": "deepen",
  "reason": "Test n=21, |D|=9: it is the first odd composite order beyond the reported census, and the threshold is exactly 512 holes. Splitting coordinates into triples gives a smaller exact test even when B meets every coset.",
  "hypothesis": {
    "idea": "Partition Z/21 into the seven triples {i,i+7,i+14}. Map a binary word x to π(x) in F₂^14 by recording two pairwise XORs per triple. Let U be the occupied triples of B, and let L_t be the image under π of words vanishing on B+t. Seek a subspace W of dimension 12−|U| meeting every L_t only at zero.",
    "why": "Two family members agree on some B+t, so their projected difference lies in L_t. Thus each coset of W contains at most one occupied projection. Within a fixed projection, differences are constant on each triple, so the fiber is a translate-agreeing family for U in Z/7. Its bound of 2^(7−|U|) gives a total of at most 2^(14−dim W)·2^(7−|U|)=512.",
    "compute": "Enumerate affine classes of 12-point B in Z/21. Verify the seven-point fiber bounds exactly and retain a basis for each successful W; its image under the quotient by each of the 21 spaces L_t must have full rank. For unresolved classes, search the original compatible-hole graph with minimum-witness anchors. A failed rank test is not a counterexample: require maximal holes, a covering translate for every pair including diagonals, and an exact down-closure count of at least 513."
  }
}
