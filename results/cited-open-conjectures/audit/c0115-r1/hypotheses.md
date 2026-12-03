{
  "risks": [
    {
      "hypothesis": "The prime is fixed and the length exponent satisfies t ≥ 3.",
      "where": "Published [6], Section 3; citing paper, Section 2.",
      "violated": "no",
      "why": "Both codes use p = 2 and t = 16. The reported binary computations stopped at t = 11, but that was the limit of the evidence, not an upper bound on the conjecture."
    },
    {
      "hypothesis": "The prime must be 3.",
      "where": "The earlier arXiv v1 formulation of [6], not the cited published version.",
      "violated": "yes",
      "why": "A binary pair cannot refute the ternary-only preprint conjecture. The published conjecture explicitly includes every prime."
    },
    {
      "hypothesis": "The two codes must have the same s.",
      "where": "[8], Section 7, for the separate rank-alone conjecture; not [6], Section 3, for rank and kernel together.",
      "violated": "yes",
      "why": "The exponents are 3 and 4. This excludes the pair from the fixed-s comparison, but the published target compares binary images across different s."
    },
    {
      "hypothesis": "The common length is the length after Gray expansion, not the additive length or the number of messages.",
      "where": "Citing paper, equation (1) and Theorem 2.2.",
      "violated": "no",
      "why": "For A, 3·3 + 2·4 = 17; for B, 4·2 + 3·1 + 2·2 + 2 = 17. The additive lengths differ, but the binary lengths are respectively 2^14·4 and 2^13·8, both 65536."
    },
    {
      "hypothesis": "The type entries are nonnegative integers with t₁ ≥ 1; a zero last entry does not shorten the tuple.",
      "where": "Citing paper, equations (1), (5)–(6). The condition tₛ ≥ 1 in Theorem 2.6 is only for a particular equivalence construction.",
      "violated": "no",
      "why": "A's final zero means there are no order-2 generator rows, not that A is a code over Z₄: its constant row has order 8. B's final entry 2 is also admissible. Neither positivity of every entry nor distinctness of the row orders is required."
    },
    {
      "hypothesis": "The codes must be the specified additive family with Carlet's Gray map, not arbitrary binary codes with the same parameters.",
      "where": "Citing paper, Section 2, equations (3) and (5)–(8).",
      "violated": "no",
      "why": "The additive columns are exactly (1,q₁a₁,…,q₆a₆), each once. Each qᵢaᵢ runs independently through its prescribed ideal, and vᵢ runs through a full coefficient system modulo the row order m/qᵢ. The formula for W uses ring addition with carries; the subsequent bit formula uses every h and is precisely the binary Gray map."
    },
    {
      "hypothesis": "Use the full, finite, zero-containing GH code, not just the rows of a normalized Hadamard matrix or a quotient by complements.",
      "where": "Citing paper, Section 1, Theorem 2.2 and Lemma 4.3.",
      "violated": "no",
      "why": "Each code has 2^17 distinct words: the Gray map is injective, and the additive evaluations at a = 0 and the six unit vectors recover the message. The zero message gives zero, and increasing u by m/2 complements every bit. Taking u < m/2 selects the normalized matrix rows, zero in column (a,h) = (0,0); the construction retains both halves. Theorem 2.2 gives minimum distance 32768."
    },
    {
      "hypothesis": "Distinct tuples must represent distinct equivalence classes, not two presentations of the same code or the exceptional binary linear class.",
      "where": "Citing paper, Theorem 2.4, Definition 3.1, Theorem 7.2 and Corollary 7.8.",
      "violated": "no",
      "why": "Both codes are reduced since s ≥ 2 and t₁ ≥ 2. Both are nonlinear: the only binary linear reduced case has s = 2 and t₁ = 2. Theorem 7.2 therefore distinguishes their different reduced tuples."
    },
    {
      "hypothesis": "The tied ranks must be exact dimensions of the full binary spans.",
      "where": "Citing paper, Section 1 and equation (10); equation (10) applies to A but not B.",
      "violated": "no",
      "why": "Equation (10) gives rank(A) = 51. For B, let c(a,h) be the binary column on all messages and S the support of a. Replace each column by the XOR of c(a restricted to T,h) over all subsets T of S, zeroing entries outside T. This invertible column change separates the rank by S: each resulting column depends only on u and v restricted to S and vanishes if any vᵢ in S is zero. Binary elimination gives total contributions 4, 21, 22 and 4 for support sizes 0, 1, 2 and 3, and zero thereafter. Thus rank(B) = 51 as well."
    },
    {
      "hypothesis": "The kernel dimension is that of the binary translation stabilizer, not the number of additive generators or the kernel of the message map.",
      "where": "Citing paper, Section 1 and Theorem 2.5.",
      "violated": "no",
      "why": "For a nonlinear reduced binary code the dimension is 1 + Σtᵢ, including the extra binary kernel vector. Both tuples sum to 7, so both kernel dimensions are 8."
    },
    {
      "hypothesis": "Inequivalence must survive translations and arbitrary coordinate permutations, not just relabelings that preserve the additive fibers.",
      "where": "Published [6]'s equivalence convention; citing paper, Section 1 and Corollaries 4.6 and 6.4.",
      "violated": "no",
      "why": "Over F₂ all nonzero coordinate scalars are 1. Even allowing translations and arbitrary permutations, equivalent codes would have equivalent derived codes. Here those are H₂^{3,4} and H₂^{2,1,2}, whose kernel dimensions are 8 and 6 respectively. This distinguishes the original codes without requiring an equivalence to preserve their ring presentations."
    },
    {
      "hypothesis": "Connectedness, simplicity, genericity, or a no-ties convention might exclude the pair.",
      "where": "No such restriction appears in the GH code definition or the published conjecture.",
      "violated": "no",
      "why": "These are finite sets of binary words, not graphs. Repeated qᵢ describe independently varying entries of equal order, not duplicated coordinates. A tie in the two numerical invariants is exactly the case the conjecture addresses."
    }
  ],
  "degenerate": false,
  "verdict": "clean",
  "summary": "At p = 2 and t = 16, the two inequivalent nonlinear reduced codes both have rank 51 and kernel dimension 8, so no hypothesis of the published rank-and-kernel conjecture excludes the pair."
}
