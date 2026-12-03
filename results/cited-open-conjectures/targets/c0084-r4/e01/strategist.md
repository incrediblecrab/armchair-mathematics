[
  {
    "idea": "In finite type B5, two parabolic generators may hide different positive neighbors even though neither generator hides them all.",
    "why": "Let D(v) be the right descent set and K = D(x) ∩ D(w). This is the largest possible J for the pair. A positive neighbor y is excluded from M_K exactly when it loses at least one descent in K. Thus one computation per pair tests every parabolic, including cases a singleton search would miss.",
    "compute": "Enumerate the 3840 signed permutations. Build each I_w by reduced-word subwords and compute ambient degrees using the 5 sign changes and 20 signed swaps. For each x ≤ w with d_w(x) = ℓ(w), form P = {tx : x < tx ≤ w, d_w(tx) > ℓ(w)}. Test whether P is nonempty and K is not contained in D(y) for every y in P.",
    "progress_signal": "A hit gives J = K and any y in P as the positive witness. Record x, w, y, ℓ(w), and the degrees of x and every upward neighbor in M_K. If the sets K minus D(y) have empty intersection, multiple generators were genuinely necessary. A complete miss rules out B5 by Corollary 1.3."
  },
  {
    "idea": "In affine A2 with J = {s1}, look for a zero-defect x whose positive reflection neighbors all reverse the same window inequality.",
    "why": "Here x belongs to M_J exactly when x(1) > x(2). If a positive neighbor y loses this descent, its maximal lift ys1 still has positive defect by Lemma 6.1, but ℓ(ys1) − ℓ(x) is even, so that lift cannot be a reflection neighbor of x. Corollary 1.4 guarantees an ordinary positive neighbor when one is needed; Corollary 1.6 does not cover this singleton J.",
    "compute": "Enumerate affine windows through length 30. Build every lower interval by subwords. Generate all downward reflection edges from each vertex by deleting one letter of a reduced word, retaining the resulting element even when the deletion is nonreduced. For x,w in M_J with q_w(x) = 0, collect all positive upward neighbors and test whether the collection is nonempty and every member satisfies y(1) < y(2).",
    "progress_signal": "Report a positive y, its lift ys1, and the complete degree list for upward neighbors retaining the descent. A miss excludes every singleton J in affine A2 through length 30 by diagram symmetry."
  },
  {
    "idea": "In the affine G2 Grassmannian, test tops one step below a spherical translation: w = s_i t_{−λ} w₀(J), where J consists of the two finite nodes, i ∈ J, and λ = aω₁∨ + bω₂∨ with 1 ≤ a,b ≤ 3.",
    "why": "For regular dominant λ, s_i t_{−λ} is a minimal representative one step below t_{−λ}. This cut breaks the spherical symmetry and can shorten long- and short-coroot strings differently. It gives 18 specific tops outside Theorem 1.5, with an exact degree count that does not assume type-A monotonicity.",
    "compute": "Build P = {g(0) : g ≤ w} by deduplicating subword images of 0, processing a reduced word for w from right to left. For p in P let m(p) be its maximal coset lift. Its ambient degree is 6 plus the sum, over positive finite roots α, of the number of nonzero integers k with p + kα∨ in P: six affine reflections fix p and the sum counts all others. For each zero-defect x = m(p), find positive m(r) ≥ x by Bruhat comparison. Test actual neighbors by m(r)x⁻¹ being an affine reflection, not merely by p and r lying on one coroot line.",
    "progress_signal": "A hit has a positive lift above x but none among its upward maximal reflection neighbors. Record (a,b,i), reduced words for x and the witness, and the six string counts at x, the witness, and every eligible neighbor. A string-count increase alone is not a counterexample."
  }
]
