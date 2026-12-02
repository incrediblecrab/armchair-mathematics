{
  "action": "deepen",
  "reason": "Test whether the interlacing found for legs sharing one direction survives when they share a plane. This changes the flat incidences while retaining an exact recurrence cheap enough to search unequal leg sizes.",
  "hypothesis": {
    "idea": "In Q^k ⊕ Q², take leg i to consist of the vectors e_i + t(1,a_i), for integers 0 ≤ t < m_i and m_i ≥ 2. Use at least three distinct slopes a_i, with some repeated. Search k=5 and 7 first, giving ranks 7 and 9.",
    "why": "Completing one leg forces every occupied leg of the same slope to be complete; completing legs of two distinct slopes forces every occupied leg to be complete. Unequal sizes on repeated and unique slopes can vary the weights of these two kinds of flags independently.",
    "compute": "Enumerate slope multiplicity partitions, using consecutive integers for distinct slopes. Encode each leg as empty, singleton, or full. Let D span the directions of the full legs. A type is flat exactly when no singleton direction lies in D; its rank is the number of occupied legs plus dim D. For a coordinatewise extension, the multiplicity is the product of m_i over empty-to-singleton transitions. Use these counts in KH*=B. Start with m_i in {2,3,8,64} modulo symmetry. For promising patterns, vary one size symbolically: each flag chooses at most one singleton per leg, so Γ is affine in that size. Screen rank 7 by cubic discriminant and rank 9 by exact Sturm counts. Confirm any failure at explicit integer sizes by recomputing from the Möbius kernel and certifying the root count."
  }
}
