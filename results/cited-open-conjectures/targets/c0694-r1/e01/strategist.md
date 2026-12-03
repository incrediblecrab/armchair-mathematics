[
  {
    "idea": "Test whether ten cosets of PSL(2,8) give a tiling in degree 9.",
    "why": "Let H act by fractional linear maps on the nine points of the projective line over F₈. H has order 504, lies in A₉, and each nonidentity element fixes at most two points. Thus no element of H is a 3-cycle or a double transposition, the only nonidentity products of two transpositions. A single block gH therefore has no internal collisions, and the required number of even centers is 7! = 10·504.",
    "compute": "Write C for the transpositions. Use the 360 even cosets gH as columns and the 360 odd cosets as rows. Column gH covers the 36 distinct rows tgH for t in C. Fix H as the first column by left translation and solve exact cover. A second run embeds the same H in A₁₀ by fixing the tenth point: there are 3,600 rows, and the target is 80 columns of size 45.",
    "progress_signal": "Return the ten or eighty coset representatives and verify that the integer coverage count is one on every odd coset. If E is the union of the selected cosets, then Y = E ∪ E(12) covers both parities uniquely. Infeasibility excludes only this prescribed right symmetry."
  },
  {
    "idea": "Test a nonlinear union of finite-field checksum fibers in degree 10, rather than a union of subgroup cosets.",
    "why": "Label positions and symbols 0 through 9 in F₁₁. For an even permutation p, use the signature s(p) = (Σ i·p(i), Σ i²·p(i), Σ i³·p(i)) modulo 11. Two distinct permutations with the same signature cannot differ in at most four positions: the zeroth moment also agrees, so the Vandermonde matrix on those positions forces every difference to vanish. Consequently each fiber is already collision-free; the question is which fibers can coexist.",
    "compute": "Count the even permutations in each of the 1,331 fibers. For every odd g, compute the 45 signatures s(tg) by swapping two entries of g. Join two signatures by an edge if they occur in the same row. Use bitsets to accumulate edges, then solve for an independent set of signatures of total fiber weight 8! = 40,320. This scans 1,814,400 odd rows but leaves only 1,331 binary decisions.",
    "progress_signal": "A list of signatures of weight 40,320 with no conflict edge specifies E explicitly. Verify independently that every odd row contains exactly one selected signature; then E ∪ E(12) is the complement. An exact weight bound below 40,320 rejects the entire checksum family, not just one choice of fibers."
  },
  {
    "idea": "Test degrees 21 and 25 for a complement invariant under even relabelings of all but two marked points.",
    "why": "This imposes conjugation symmetry, not a left or right period: membership can depend on the cycles containing the two marks, their separation on a common cycle, and the cycle lengths elsewhere. That gives a compact search in degrees where enumerating permutations is impractical. Using alternating rather than symmetric relabelings allows two different decisions when a marked cycle type splits.",
    "compute": "Let K = A_{n−2} fix the marks individually. Enumerate marked cycle types, splitting each into two K-orbits exactly when its mark-fixing centralizer has no odd element. For each odd orbit representative g and even orbit O, count M[g,O] = |{t in C : tg lies in O}|. Count transpositions, not just distinct orbit labels: an entry greater than one forbids selecting that column. Solve Mx = 1 with binary x.",
    "progress_signal": "The certificate is the selected marked orbit list, including split-orbit labels, and an independently regenerated integer row sum of one for every odd representative. Conjugation by K carries each representative row to every row in its orbit, so this check certifies the full complement E ∪ E(12) without expanding Sₙ. An infeasible matrix rules out only this relabeling symmetry."
  }
]
