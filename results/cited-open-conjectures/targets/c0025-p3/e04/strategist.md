[
  {
    "idea": "Test the simple group G = ²E₆(2) on cosets of H = F₄(2), Fi₂₂, or Ω₁₀⁻(2).",
    "why": "These are the three maximal stabilizer types singled out in Burness–Tong-Viet, Proposition 3.9, because each misses only two prime divisors of |G|. The paper establishes that classes are missed, not how much of G they comprise. It also identifies stored class fusions for all three embeddings.",
    "compute": "Load the simple ambient table ²E₆(2) in GAP's Character Table Library. For each embedding, take its stored fusion f and sum the ambient class sizes outside Set(f) to obtain D. Use the fusion for that embedding, not a merely possible fusion or a table for an automorphism group.",
    "progress_signal": "Return the three exact fractions D/|G|. For the smallest, retain the missed class labels and sizes: they give a reproducible counterexample precisely if 325D < 89|G|."
  },
  {
    "idea": "Test Ω₇(3), Ω₇(5), and Ω₉(3) on each of their two orbits of nonsingular lines, distinguished by square versus nonsquare norm.",
    "why": "In odd dimension every determinant-one isometry has eigenvalue 1. The question is whether its eigenspace represents the requested norm type; the −1 eigenspace gives a second chance to fix a line of that same type. This mechanism is absent from the unitary line actions in the log.",
    "compute": "Use natural-module conjugacy classes of Ω itself, not all of SO. For each representative g, restrict the quadratic form to ker(g−I) and ker(g+I). A restriction of rank zero represents neither nonzero norm type, rank one represents the type of its diagonal coefficient, and rank at least two represents both. For each type separately, add the class size to D exactly when neither restriction represents it.",
    "progress_signal": "One class pass per group gives six exact proportions without constructing cosets. Record the two restriction ranks and any rank-one coefficient types for each missed class, so the fixed-line test can be checked independently."
  },
  {
    "idea": "Search Aₙ/H for 8 ≤ n ≤ 16 with H a proper subgroup acting primitively on the n letters, starting with PΓL₂(8) in A₉, M₁₁ in A₁₁, and M₁₂ in A₁₂.",
    "why": "These stabilizers preserve neither a subset nor a block partition. There is a useful near miss in degree seven: GL₃(2) in A₇ misses exactly the cycle types (3,1⁴), (3,2²), and (5,1²), giving (70+210+504)/2520 = 14/45.",
    "compute": "Take the even proper groups from GAP's primitive-group library in the stated degrees. Mark the ambient classes hit by representatives of H-classes. For a cycle type with multiplicities mᵢ, its total size is n!/∏ᵢ(i^{mᵢ}mᵢ!). When all lengths are distinct and odd, mark the two half-classes separately using the parity of a conjugator to a fixed representative. Sum the unmarked sizes; no coset enumeration is needed.",
    "progress_signal": "First recover 784 missed elements for the A₇ control. Then report the minimizing (n,H), its missed classes, and the integer 325D−89|Aₙ|. A negative value certifies a violation; a nonnegative minimum excludes this entire finite search range."
  }
]
