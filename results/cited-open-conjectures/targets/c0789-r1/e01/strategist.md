[
  {
    "idea": "At s=15, search for a quotient biplane with A6 symmetry, without requiring its signing to preserve that symmetry.",
    "why": "The paper rules out 4 ≤ s ≤ 14. At the first open order, label the 16 blocks through a point p by a distinguished symbol 0 and the 15 two-element subsets of {1,…,6}. The other 120 points are the edges of K16: each records the two blocks through p containing it. Each block missing p is therefore a spanning 2-factor. Its two neighbors of 0 determine it uniquely, since the corresponding two edges already share the block labeled 0.",
    "compute": "Under A6 the neighbor pairs form just two orbits: 60 intersecting pairs and 45 disjoint pairs. For representatives {12,13} and {12,34}, enumerate 2-factors as unions of edge orbits of their stabilizers (orders 6 and 8), enforcing degree two. Develop each seed under A6; discard an orbit as soon as two blocks meet in other than two points. Combine one surviving orbit of each type with the 16 blocks through p. Filter by binary rank 60, then solve Lemma 2.7 over F2 on all flags, not just flag orbits.",
    "progress_signal": "A compatible pair of orbits gives an explicit 121-point biplane. It counts as a counterexample only with a signing W whose exact integer products are WWᵀ=16I and |W||W|ᵀ=14I+2J."
  },
  {
    "idea": "At s=17, search for a relative difference set in the nonabelian group G=C77 ⋊ C4, with a compact seven-element layer.",
    "why": "Take generators a,t with tat⁻¹=a⁴³; 43²≡1 mod 77, and z=t² is the unique involution. This is not a cyclic modular ruler. In the four cosets of C77, layer sizes (7,5,4,2) give exactly the required counts of ordered differences by coset: (76,77,76,77), excluding the identity and z.",
    "compute": "Write D={aˣtʲ : x∈Aⱼ}. Enumerate seven-mark rulers A₀ in [0,27] containing 0, starting with span 25. For the other three layers, enumerate shapes up to translation by requiring that their internal differences, together with those of A₀, cover each nonzero residue modulo 77 exactly once. This is exact cover on just 38 unsigned distances. Restore the three offsets modulo 77 and reject repeated cross-layer differences, testing the t² coset first.",
    "progress_signal": "A completed distance cover is only a candidate. Output the four offset layers and the histogram of dd′⁻¹ over ordered distinct d,d′∈D. Counts zero at 1,z and one at each of the other 306 elements certify that the right translates Dg give the required plane."
  },
  {
    "idea": "At s=17, search for a sharply deranged family made of translation orbits of fractional linear permutations with at most one pair of outputs swapped.",
    "why": "On the 18 symbols of the projective line over F17, a swap changes agreement counts while keeping the candidate pool small: at most 4,896 × 154 maps before filtering. The pool is closed under inversion and translation conjugacy. Translations fix ∞ and act freely by conjugation on the eligible maps because each sends ∞ to a finite symbol.",
    "compute": "Generate the maps, discard those with a 1- or 2-cycle, and normalize each translation orbit by g(∞)=0. Bundle each orbit with the orbit of its inverse; these are distinct and give 34 maps. Reject bundles failing the one-agreement test internally, except for inverse pairs. Join two surviving bundles when every cross-pair agrees exactly once; translation symmetry lets one test representatives against translates. Search this graph for an 8-clique.",
    "progress_signal": "An 8-clique gives eight explicit seeds expanding to 272=17·16 permutations. Verify distinctness, inverse closure, cycle lengths, and exactly one agreement for every distinct noninverse pair: this is the certificate from Proposition 2.13. A smaller clique or a timeout is not a counterexample; an exhaustive miss excludes only this pool."
  }
]
