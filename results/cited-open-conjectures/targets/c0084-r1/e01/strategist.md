[
  {
    "idea": "Search near the longest element in finite E8. Use the paper’s numbering, J = S − {s7}, and every maximal representative w with 1 ≤ 120 − ℓ(w) ≤ 4.",
    "why": "Table 1 gives a near miss at w = s7 w0: the lifted defects are 0 and 1, but the positive vertex is exactly s7 x, so it is detected. Nearby tops test whether that detecting edge disappears while positive defect survives elsewhere.",
    "compute": "Enumerate the 240 right cosets via the highest-root orbit and store their maximal lifts. For k = 120 − ℓ(w), compute q_w(u) = k − #{t : tu is outside I_w} using all 120 reflections. Membership in I_w is constant on each right coset, but count a neighbor as a detector only when tu itself is the maximal lift. By Lemma 6.1, a positive witness z above x can always be replaced by its maximal lift.",
    "progress_signal": "First recover degrees 119 and 120 for the Table 1 pair. A hit must give words for x, w, z with x ≤ z ≤ w, degree greater than ℓ(w) at z, and degree exactly ℓ(w) at x and every listed upward maximal-lift neighbor."
  },
  {
    "idea": "Test parity obstruction in affine A3 with cyclic numbering and J = {s0,s2}, two commuting nodes. Search all w in M_J of length at most 14.",
    "why": "Ordinary lookup holds here, but this is not a Grassmannian quotient. If a positive neighbor y lacks exactly one J-descent, its maximal lift is one step above y. That lift has the same length parity as x, so it cannot be a reflection neighbor of x.",
    "compute": "Build each I_w by subwords. For every vertex v, delete each letter of one reduced word and add the resulting downward reflection edge, even when the remaining word is not reduced. For each x in M_J of degree ℓ(w), form P, the set of all positive-defect upward neighbors before imposing the descent restriction.",
    "progress_signal": "The exact hit condition is P nonempty and P disjoint from M_J; any member of P is already the required positive witness. By Corollary 1.4, a null scan rules out every counterexample for this J through the stated length, not just those explained by parity."
  },
  {
    "idea": "Test spherical tops in affine G2 with J the two finite nodes: w = max(W_J t^λ W_J), where λ = aω1∨ + bω2∨ and a,b are nonnegative integers with 1 ≤ a+b ≤ 4.",
    "why": "The six coroot directions give an exact degree count on a small lattice set. Long and short coroot lines can contribute differently, making it possible to test for a degree rise without assuming that failure of monotonicity implies failure of lookup.",
    "compute": "Build I_w by subwords and record P = {u(0) : u in I_w}. At p in P, sum |P ∩ (p + Zβ∨)| − 1 over the six positive finite roots β. Affine reflections give exactly these quotient neighbors; Lemma 6.1 adds 6 to obtain the full degree. For each candidate x, test the actual maximal lifts for reflection adjacency, not just whether their lattice points lie on one coroot line.",
    "progress_signal": "Save the six line counts at x, at every upward maximal-lift neighbor, and at a witness z with x ≤ z ≤ w. A hit has sums exactly ℓ(w) − 6 throughout the tested neighborhood and a strictly larger sum at z; the parameter pair and lift words make the certificate reproducible."
  }
]
