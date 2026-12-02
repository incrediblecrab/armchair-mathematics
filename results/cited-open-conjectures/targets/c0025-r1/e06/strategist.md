[
  {
    "idea": "Test F₄(2) on G/H, where H = Ω₈⁺(2):S₃ is the normalizer of the long-root D₄ subsystem.",
    "why": "Unlike the tested Sp₈(2) stabilizer, H contains elements inducing triality on D₄. Those outer cosets can meet classes missed by the connected subsystem. The forced losses at orders 13 and 17 total only 1/13 + 2/17 = 43/221.",
    "compute": "First sum the sizes of all G-classes whose element order does not occur in H. If that does not exclude H, use the ATLAS character tables and the class fusion for the full normalizer, not just Ω₈⁺(2). Sum 1/|C_G(g)| over classes outside the fusion image. If using possible fusions instead of a documented inclusion, accept a numerical result only if every admissible fusion gives that same sum.",
    "progress_signal": "After orders 13 and 17, the remaining derangement mass must be strictly below 438/5525 for a counterexample. A list of further missed classes reaching that budget rules out this action without resolving the remaining fusion."
  },
  {
    "idea": "Search Aₙ/H for 8 ≤ n ≤ 24 with H proper and primitive on the original n letters, rather than a partition stabilizer.",
    "why": "A₈/AGL₃(2) gives a nearby calibration: its degree-15 action is the point or hyperplane action of GL₄(2), with δ = 13/45. Other primitive stabilizers can meet long-cycle classes that the partition sieve excluded.",
    "compute": "Take the all-even proper groups from GAP's primitive-group library in these degrees. Screen by summing Aₙ-class sizes for element orders not dividing |H|. For survivors, map one representative of every H-class to its Aₙ-class. For a cycle type with distinct odd parts, distinguish the two split classes by the parity of a conjugator to a fixed representative. Count each hit class once.",
    "progress_signal": "Recover 5,824 derangements out of 20,160 for the A₈ calibration. For each survivor record H's library ID and the missed class sizes; their sum D certifies a counterexample exactly when 325D < 89·n!/2."
  },
  {
    "idea": "Test PSL₂ₘ(3) on quadratic extension-field structures for m = 2, 3, 4, 5, with stabilizer the projective image of ΓLₘ(9) ∩ SL₂ₘ(3).",
    "why": "A fixed field structure need only be normalized, not centralized. Frobenius-semilinear elements can therefore fix a structure even when they commute with no copy of F₉. Over F₃ the two base-field eigenvalues 1 and −1 are exactly a Frobenius-coset spectral pair.",
    "compute": "Enumerate determinant-one GL₂ₘ(3) rational canonical types. Mark a type as F₉-linear iff every individual elementary divisor of odd irreducible degree has even multiplicity. For the semilinear coset, enumerate GLₘ(3) Shintani norm types: replace each elementary divisor f(x)^e by f(x²)^e and factor. Mark the union, with no double counting. Sum 2/|C_GL(g)| over unmarked determinant-one types. This weight is valid because the field stabilizer realizes both determinants, so GL and SL have the same orbit; scalar matrices act trivially.",
    "progress_signal": "Report separately the mass added by the semilinear coset beyond the linear subgroup. The two masks and the exact unmarked mass certify the result for each m without constructing the coset permutations."
  }
]
