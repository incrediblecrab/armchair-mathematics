[
  {
    "idea": "Test two-step signed flags in B₇ and B₈ with J = S ∖ {s₁,sₙ}. Look for a defective reflection that changes both the distinguished signed entry and the sign pattern, but leaves the resulting permutation nonmaximal.",
    "why": "The two projections obtained by forgetting one flag component are each degree-monotone by Theorem 1.7, but their common refinement is not. Thus the number of reflections passing both Bruhat tests can rise even when neither individual count rises. Table 1 establishes a rise, not a counterexample.",
    "compute": "With sₙ the sign flip, encode a flag F by its first signed entry and the sign of each absolute value. There are 896 and 2,048 flags, respectively. Tabulate the two projected Bruhat orders. For each maximal top w and flag F, compute d_w(m(F)) by counting all n² left reflections t for which tF passes both projected bounds, including reflections fixing F. Here m(F) is the maximal lift. An upward move is eligible only if t m(F) = m(tF) and length increases.",
    "progress_signal": "Find a zero-defect start with a defective move changing both components that fails the maximal-lift test. Count all remaining eligible detectors, including moves changing only one component. If none remain, report x, w and the defective endpoint as signed permutations, with ℓ(w) and the complete eligible degree list."
  },
  {
    "idea": "Test the bottom of the central-node quotient in affine D̃₄. Let c be the center, J the four commuting leaves, x = w₀(J), and require c to be a left descent of w.",
    "why": "This choice makes the only simple upward move cx harmless: left multiplication by c preserves I_w and its degrees. More strongly, tx is an eligible upward neighbor exactly when t ≤ w is a reflection with D_R(t) = {c}. Right-coset stability gives d_w(tx) = d_w(t), so the entire proposed detector set can be tested directly.",
    "compute": "Enumerate w = vx for minimal right-coset representatives v of length at most 14. Build I_w by subwords. Keep precisely the tops with c a left descent and exactly ℓ(w) reflections in I_w: that count is d_w(e) = d_w(x). Compute full degrees by single-letter deletions at every vertex, retaining nonreduced deletion products. For any defective vertex p, take z = max(pW_J); then x ≤ z ≤ w and its defect is unchanged.",
    "progress_signal": "Count retained tops with a defective z before testing the nonsimple reflections with sole right descent c. A top with no defective reflection in that list gives a certificate: output words for x, w, z and the degrees at z and at every listed tx."
  },
  {
    "idea": "Force two ineligible defective neighbors at once using a five-point A₂ slice in the hyperbolic triangle m_ab = m_bc = 3, m_ac = ∞, with J = {a,b}.",
    "why": "Let r,s be the intrinsic simple reflections of a conjugate A₂ subgroup H and x the minimum of Hx. If w contains rsx and srx but not rsrx, the slice degree is 2 at x and 3 at both rx and sx. Since H is maximal dihedral, Proposition 3.3 guarantees positive full defect at both endpoints whenever d_w(x) = ℓ(w). This supplies a witness before searching for competing detectors.",
    "compute": "Enumerate nonstandard conjugates of ⟨a,b⟩ and ⟨b,c⟩ by words of length at most 4, and x in M_J of length at most 7. Keep coset minima for which both rx and sx lose a required right descent. Among M_J tops of length at most 14, intersect the upper sets of rsx and srx and subtract the upper set of rsrx. For each surviving top, compute full degrees from its deletion graph and test every upward reflection neighbor of x, not just covers.",
    "progress_signal": "A surviving five-point slice with d_w(x) = ℓ(w) certifies two hidden witnesses. Count eligible defective neighbors outside H; zero gives a counterexample. Report r,s,x,w, the directly computed d_w(rx), and every eligible endpoint with its degree."
  }
]
