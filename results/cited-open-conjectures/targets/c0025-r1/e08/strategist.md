[
  {
    "idea": "Test the sporadic Suzuki group Suz on the 1,782 vertices of the Suzuki graph, with stabilizer G₂(4).",
    "why": "G₂(4) contains every prime divisor of |Suz| except 11. The logged degree-416 calculation concerns the neighbors of one vertex: an element fixing no neighbor can still fix a vertex elsewhere. The global action has a separate, inexpensive exact test.",
    "compute": "The rank-three graph has parameters (1782,416,100,96). Its two nonconstant adjacency eigenspaces have dimensions 780 and 1001, so the vertex permutation character is π = 1 + χ₇₈₀ + χ₁₀₀₁. Read these constituents from the GAP character table of Suz; if a degree is ambiguous, distinguish the candidates by counting fixed vertices of ATLAS class representatives in the degree-1782 representation. Sum the sizes of exactly the classes with π(g) = 0.",
    "progress_signal": "Return the zero-class labels, their sizes, and their sum D. Separating the order-11 contribution from the other zero classes shows exactly what the prime-divisor screen missed; 325D < 89|Suz| certifies a counterexample."
  },
  {
    "idea": "Test PSU₆(2)/Sp₆(2), of degree 6,336, where projectivization lets three scalar lifts witness a fixed coset.",
    "why": "The stabilizer misses only the prime 11. The two order-11 classes have centralizer order 11, so their combined derangement mass is 2/11. A counterexample is possible precisely if all other missed classes contribute less than 329/3575.",
    "compute": "Use a binary symplectic Gram matrix as a Hermitian matrix over F₄, giving H = Sp₆(2) inside S = SU₆(2). For each H-class representative h, form h, ωh and ω²h, where ω generates F₄×. Deduplicate these matrices up to S-conjugacy, not general linear conjugacy. For each distinct resulting S-class representative x, add 1/|C_S(x)| to the fixed-coset mass. Its complement is the exact projective δ because the action upstairs has stabilizer Z(S)H.",
    "progress_signal": "Record which classes are added by the scalar twists rather than counting a class three times. Report the exact residual δ − 2/11 and compare it directly with 329/3575."
  },
  {
    "idea": "Test the binary deleted permutation embeddings A₉ < Ω₈⁺(2) and A₁₂ < Ω₁₀⁻(2), using each alternating group as the coset stabilizer.",
    "why": "A₉ contains every prime divisor of Ω₈⁺(2), but even an element order does not determine coverage. Its order-15 permutations have cycle type (5,3,1), so none has a primitive fifteenth root as an eigenvalue. This distinguishes missed classes without assuming that every order-15 class is missed.",
    "compute": "On the even-weight binary vectors of length n use Q(v) = wt(v)/2 mod 2; for n = 12 quotient by the all-ones vector. Map representatives of all Aₙ-classes into the resulting orthogonal space, including both halves of split cycle types. Fuse them by conjugacy in Ω, not the full orthogonal group. Subtract the sum of reciprocal Ω-centralizer orders over distinct hit classes from 1.",
    "progress_signal": "For n = 9, check a mandatory missed mass of 2/15: multiplication by a primitive element of F₁₆ on a 4-space, paired with its inverse transpose on the dual, has full orthogonal centralizer of order 15. Its orthogonal class therefore splits into two missed Ω-classes. The complete fusion gives an exact δ for each embedding."
  }
]
