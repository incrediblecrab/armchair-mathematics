[
  {
    "idea": "Count distinct critical-line zeros of odd order. Write O(T) for their count, S(T) for the simple count, and N(T) for the total multiplicity.",
    "why": "An odd-order zero contributes either one to S(T) or at least three to N(T). Thus 3 O(T) ≤ N(T) + 2 S(T) whenever N(T) > 0. Sign changes can certify odd-order zeros without certifying simplicity.",
    "compute": "Prove the inequality in Lean by summing the pointwise bound over the support of zetaZeroOrder in the truncation. When N(T) > 0 this support is finite by the definition of ∑ᶠ; when N(T) = 0 the target density inequality is automatic.",
    "progress_signal": "Compile the conditional theorem that an ε-form lower bound of 7/20 for O(T) implies SimpleCriticalLowerDensityAtLeast (1/40), using the odd-count estimate with tolerance 2ε/3. The 7/20 estimate itself remains an analytic target."
  },
  {
    "idea": "Detect simplicity with a mollified derivative moment rather than a count of sign changes.",
    "why": "On a finite set F of critical-line zeros, the real weight w(ρ) = Re(M(ρ) · ζ′(ρ)) vanishes at every multiple zero. Cauchy–Schwarz therefore bounds (∑ w)² by the number of simple zeros in F times ∑ w².",
    "compute": "First formalize the Finset inequality (∑ w)² ≤ #{ρ ∈ F : w(ρ) ≠ 0} · ∑ w² for arbitrary real weights. Separately prove that at a nontrivial zero, deriv riemannZeta ρ ≠ 0 implies analyticOrderAt riemannZeta ρ = 1.",
    "progress_signal": "Compile a bridge from eventual estimates ∑ w ≥ a N(T) and ∑ w² ≤ b N(T), with a,b > 0, to SimpleCriticalLowerDensityAtLeast (a²/b). This identifies exactly which two analytic estimates would yield an explicit constant."
  },
  {
    "idea": "Certify individual simple critical-line zeros with reflection-invariant disks and Rouché's theorem.",
    "why": "A disk centered on Re(s) = 1/2 is invariant under s ↦ 1 − conj(s). If it contains exactly one zeta zero counted with multiplicity, that zero is simple and reflection fixes it, so it lies on the line.",
    "compute": "First prove the Lean lemma for a zero multiset in one disk: cardinality one and reflection-invariant membership force its sole entry to have real part 1/2 and multiplicity one. For a disk of radius r contained in the strip, the concrete Rouché certificate to target is ‖ζ(s) − a(s−c)‖ < ‖a‖r on its boundary, with a ≠ 0.",
    "progress_signal": "Compile the finite-family consequence: k pairwise disjoint certified disks in 0 < Im(s) ≤ T give k ≤ S(T) when N(T) > 0. A positive density would then require sufficiently many successful certificates, not merely one verified disk."
  }
]
