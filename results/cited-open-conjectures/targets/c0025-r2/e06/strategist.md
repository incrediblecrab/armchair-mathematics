[
  {
    "idea": "Test the Rudvalis group Ru on the 4,060 cosets of H = ²F₄(2), the full automorphism group of the Tits group.",
    "why": "Here Ru is the simple permutation group. The outer coset H ∖ H′ can meet Ru-classes missed by H′, so the Tits equality calculation does not settle this action.",
    "compute": "Use the ATLAS degree-4,060 representation, or the stored fusion for this embedding in GAP. For each Ru-class C, compute the fixed-point count π(C). Check π(1) = 4060 and ⟨π,π⟩ = 3, the known rank. Sum |C| over exactly the classes with π(C) = 0 to obtain D.",
    "progress_signal": "Identify which Ru-classes are hit only by H ∖ H′ and how much mass they recover. The zero-class list and its sizes certify a counterexample precisely if 325D < 89|Ru|."
  },
  {
    "idea": "Test PSUₙ(2) on nonsingular Hermitian lines for n = 6, 9, 12, rather than on the singular lines in the log.",
    "why": "A matrix fixes a nonsingular line exactly when some scalar eigenvalue has a Jordan block of size one: its eigenspace then has nonzero quotient by its radical. Thus a single simple eigenvalue can supply a fixed point. Since 3 divides n, passing from the full unitary group to determinant one can change the proportion.",
    "compute": "Use the unitary conjugacy-class partition formula, tracking dimension and determinant in the three-element scalar group. For each of the three scalar eigenvalues, forbid parts of size one but allow all larger parts; leave nonscalar orbits unrestricted. Weight each type by its reciprocal full-unitary centralizer order. Three times the determinant-one coefficient in dimension n is the exact δ; quotienting by the center does not change it.",
    "progress_signal": "With the block restriction removed, the determinant-one coefficient must be 1/3 in each target dimension. With it imposed, report the three exact coefficients: one below 89/975 gives a counterexample."
  },
  {
    "idea": "Test G = Ω₁₀⁻(2) on quadratic extension-field structures, with H the normalizer in G of the scalar subgroup of order three on F₄⁵.",
    "why": "For the quadratic form Q(v) = h(v,v) from the standard Hermitian form, H is the full unitary isometry group U₅(2). It contains a cyclic torus of order 33 but has neither 7 nor 17. The question is how much additional mass is missed among orders that H does contain.",
    "compute": "Restrict one matrix representative of each U₅(2)-class to F₂ and identify its class by orthogonal conjugacy in O₁₀⁻(2). Full-orthogonal fusion suffices here: coordinatewise squaring normalizes H and has rank(Frob − I) = 5, so it lies outside G. Consequently, if a split O-class meets H, both G-halves meet H. Sum the sizes of the unhit O-classes lying in G.",
    "progress_signal": "First sum the ambient classes of orders divisible by 7 or 17 to get the forced missed mass. Then list every additional missed class after fusion. Compare the complete integer total D with 89|G|/325, not just the forced mass."
  }
]
