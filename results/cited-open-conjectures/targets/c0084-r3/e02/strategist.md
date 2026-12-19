[
  {
    "idea": "Search near the longest element in E8 with J = S ∖ {s6,s7}, using the paper’s numbering. Take w = w₀v with 3 ≤ ℓ(v) ≤ 8 and right descent set D_R(v) = {s6,s7}.",
    "why": "Table 1 gives a degree increase near w₀ for the single omitted node s7. Requiring both s6 and s7 to be right ascents of w gives tops that are maximal for neither single-node quotient. This tests a new two-mark obstruction rather than retesting the table entry.",
    "compute": "Index the 13,440 cosets by the E8 orbit of (θ, θ−α7), with θ the highest root. Recover maximal lifts by appending w₀(J) to shortest orbit words; compute quotient ideals by subwords. For k = ℓ(v), count b(u) = |{t : tu ≰ w}| over all 120 reflections. Then q_w(u) = k−b(u) exactly. At each maximal x ≤ w with b(x)=k, enumerate every upward reflection image below w, retaining its actual right descents.",
    "progress_signal": "Count positive images before and after the maximality test. A nonzero count before and zero after is decisive: any discarded image y with b(y)<k is itself the witness. Report x,w,y and the reflection labels and degrees of every literal maximal upward neighbor."
  },
  {
    "idea": "Test affine G₂ Grassmannian tops that are not maxima of finite-Weyl double cosets, in successive length bounds 24, 40 and 60.",
    "why": "A reflection can reach a positive coset along a long- or short-coroot string without reaching its maximal representative. Here the distinction is an exact finite-Weyl-element equality. Omitting double-coset maxima targets intervals where finite Weyl symmetry cannot automatically supply another image.",
    "compute": "Take J to be the finite G₂ nodes. Write m(λ)=t_λ v_λ for the maximal lift of a coroot-lattice point. For each top w, enumerate P_w={λ : m(λ)≤w} by subwords. Then d_w(m(λ)) is the sum, over the six positive finite roots α, of |P_w ∩ (λ+ℤα∨)|: each point on each string specifies one affine reflection, including the reflection fixing λ. For μ≠λ on that string, the actual image is t_μ s_α v_λ, so it is maximal exactly when v_μ=s_α v_λ. Test upwardness by length.",
    "progress_signal": "For each zero-defect bottom, independently find a positive coset above it by quotient Bruhat order. A failure requires such a witness and zero positive upward string images passing the finite-part equality. Record the six string counts for the bottom, witness and every literal maximal upward neighbor."
  },
  {
    "idea": "Look for two descents that block different detectors in the crystallographic hyperbolic triangle m_ab=6, m_bc=4, m_ac=2.",
    "why": "A positive neighbor might retain descent a but lose b, while another retains b but loses a. Both singleton tests would detect the defect, but J={a,b} would miss it if no positive neighbor retained both. More generally, the strongest admissible test for fixed x,w uses C=D_R(x)∩D_R(w): every eligible J is contained in C, and enlarging J changes neither defects nor the witness.",
    "compute": "Enumerate length balls through 10, 12 and 14 using integral simple-root matrices. For each vertex delete every letter in one reduced word, keeping even nonreduced deletion products: strong exchange gives all downward reflection edges, not just covers. Build each I_w using the covers, count degrees using all edges, and propagate a positive witness downward through covers. For each zero-defect x with a witness, test the actual upward neighbors for C ⊆ D_R(tx). Every proper parabolic of this triangle is finite.",
    "progress_signal": "Tabulate which shared descents each positive upward neighbor retains. The distinctive certificate is a two-element C for which both singleton tests succeed but no neighbor retains the pair. Keeping the independently propagated witness also detects a failure with no positive ordinary neighbor, without assuming ordinary lookup in hyperbolic type."
  }
]
