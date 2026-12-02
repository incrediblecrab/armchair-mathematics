[
  {
    "idea": "Test whether spreading the last level across branches beats consecutive filling without changing any degree or level size.",
    "why": "Consecutive filling keeps many leaf pairs close, but leaves in a sparsely filled branch can have large distance-row sums. Spreading the new leaves tests whether reducing those sums matters more to the Perron root.",
    "compute": "Start with the 46-vertex cubic tree full through depth 4. Choose k of its 24 leaves and attach two children to each, for 1 ≤ k ≤ 23. The complete comparator C chooses the first k leaves in left-to-right order. Enumerate choices up to symmetry by sorting child-subtree codes at each vertex; there are only 1,771 patterns even including k=0 and k=24. Compute integer distances and bound each radius using the minimum and maximum coordinate ratios (Dx)_i/x_i with x=D^m·1.",
    "progress_signal": "A winning certificate is a 24-bit mask and positive integer vectors x,y with max_i (D_T x)_i/x_i < min_i (D_C y)_i/y_i. Reverse separations exclude individual patterns; resolve any persistent overlap by exact largest-root isolation."
  },
  {
    "idea": "Test whether fewer leaves and more intermediate-degree vertices beat full degree saturation in a compact degree-four tree.",
    "why": "At n=3a+2 the complete tree has only degrees 1 and 4. Changing that degree sequence can reduce the number of peripheral leaves, while placing the largest degrees first limits the cost in depth. No rearrangement of full sibling groups tests this tradeoff.",
    "compute": "For 6 ≤ a ≤ 26 and 1 ≤ j ≤ 4, use a−j vertices of degree 4, b of degree 3, c of degree 2, and leaves for the rest, taking every nonnegative solution of 2b+c=3j. Build each tree by assigning degrees in descending breadth-first order. First discard it if its exact mean distance-row sum 2·sum_e s_e(n−s_e)/n, where s_e is one side size of edge e, exceeds a certified upper bound for the complete tree. Compare survivors by exact Perron bounds.",
    "progress_signal": "Save (a,j,b,c) and disjoint rational intervals with the candidate's radius strictly below the complete tree's. The tuple reconstructs the tree. A negative sweep excludes these breadth-first realizations, not every tree with those degree counts."
  },
  {
    "idea": "Look for a spectral-order reversal when identical binary branches are grown from every leaf of a seed whose diameter is one larger than the complete tree's.",
    "why": "Repeated growth preserves the diameter disadvantage but shifts most vertices into descendants of the original leaves. A seed with a longer exceptional path could still have shorter distances between the leaf groups that dominate after growth.",
    "compute": "For each even seed order s from 12 to 20, enumerate trees on (s−2)/2 core vertices of maximum degree at most 3. Attach leaves until every core vertex has degree 3; retain seeds of diameter diam(C_s)+1. For t=0 through 6, grow two children at every current leaf per round, giving n=(s+2)·2^t−2. Apply the same growth to C_s: its consecutive last level makes the result C_n. For each tree use singleton seed vertices and one cell per original leaf per new depth. Binary symmetry makes the integer distance sums from a representative into each cell an exact quotient with the same Perron root.",
    "progress_signal": "Record the core edge list, first winning t, and disjoint rational intervals for the two quotient Perron roots. Comparing also at t=0 distinguishes a genuine growth-induced reversal from a seed that was already a counterexample."
  }
]
