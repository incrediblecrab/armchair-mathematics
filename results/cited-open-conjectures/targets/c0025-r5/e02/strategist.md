[
  {
    "idea": "Test F₄(2) on the 69,888 cosets of its standard B₄(2) subsystem subgroup H ≅ Sp₈(2).",
    "why": "This is a full-rank subgroup, not a parabolic. W(F₄) acts as S₃ on the three cosets of W(B₄), so exactly one third of Weyl group elements miss every conjugate of W(B₄). That gives a torus-type benchmark, not a bound: at q = 2 the actual class sizes and nonregular elements can shift the proportion.",
    "compute": "Use the GAP Character Table Library fusion from S8(2) to F4(2). Take the complement of its image in the parent class list and sum those class sizes to obtain D. Check the subgroup index is 69,888. As a control, the same computation on the degree-2,925 Tits action must give D = 4,921,344.",
    "progress_signal": "Return the missing parent class labels, their sizes, and 325D − 89|F₄(2)|. A negative integer certifies a counterexample; zero only ties the Tits action."
  },
  {
    "idea": "Test Ω₂ₘ₊₁(3) on each of its two nonsingular line orbits separately, for m = 3, 4, 5.",
    "why": "Every odd-dimensional determinant-one isometry has eigenvalue 1. The question is whether its eigenspaces contain a line of a specified norm. The spinor-norm restriction defining Ω could favor one norm over the other, an effect invisible in an unrestricted projective-point count.",
    "compute": "Take Q = z² + Σxᵢyᵢ. Use classical SO class representatives and retain the classes of square spinor norm. For each representative g, restrict Q to ker(g−I) and ker(g+I). These are the only possible fixed-line eigenspaces over F₃. A restriction of rank at least two represents both nonzero norms; rank one represents only its diagonal coefficient, and rank zero neither. For each a = 1, 2, sum the SO class sizes for which neither restriction represents a, obtaining Dₐ.",
    "progress_signal": "The retained class sizes must sum to |Ω|. An SO class splitting in Ω needs no adjustment because the norm test is constant on the whole SO class. Report both integers 325Dₐ − 89|Ω| at each rank; either can certify a violation independently."
  },
  {
    "idea": "Test the Mathieu subgroup embeddings HS/M₂₂, McL/M₂₂, Co₂/M₂₃, and Co₃/M₂₃.",
    "why": "In each pair the stabilizer contains elements of every prime order occurring in the parent. That does not imply a small derangement proportion, but it removes one easy obstruction and isolates a concrete question: how much parent class mass is missed at composite orders or at orders shared with the stabilizer?",
    "compute": "For each pair, first sum parent class sizes at orders absent from the subgroup table, obtaining L. Then use the stored subgroup-to-parent class fusion to sum the missed classes at shared orders, obtaining S. The exact derangement count is L + S. The respective coset degrees are 100, 2,025, 4,147,200, and 48,600; no coset enumeration is needed.",
    "progress_signal": "If 325L ≥ 89|G|, the order data alone exclude that action. Otherwise the decisive output is the missed class list and 325(L + S) − 89|G|. This distinguishes a genuine violation from a misleadingly small prime-order count."
  }
]
