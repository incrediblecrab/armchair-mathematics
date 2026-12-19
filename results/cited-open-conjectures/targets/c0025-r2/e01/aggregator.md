[
  {
    "idea": "Run one GAP class-fusion sweep for the sporadic coset actions.",
    "why": "These are the cheapest exact decisions: one verified subgroup fusion settles an entire action, regardless of its degree. No supplied calculation gives a strict counterexample.",
    "compute": "Test Fi22/(2.U6(2)), Fi23/(2.Fi22), and Fi24'/Fi23, together with M12/M11, M12/PSL2(11), M24/M23, HS/M22, McL/M22, Co2/M23, and Co3/M23. For each embedding H < G, take the G-class labels outside the image of the H-to-G class fusion. These are exactly the deranging classes. Sum their sizes to obtain D; resolve ambiguous fusions using subgroup representatives rather than taking the union of possible images.",
    "progress_signal": "The control M11/PSL2(11) must omit exactly 4A, 8A, and 8B, giving D/|G| = 3/8. A strict hit is certified by the embedding, omitted labels, class sizes, and 325D < 89|G|."
  },
  {
    "idea": "Test the Ree octagon line action of ²F₄(8), then extend the same computation to q = 2^(2m+1).",
    "why": "This changes the field size while retaining the parabolic that gives equality for the Tits group at q = 2. That makes q = 8 the informative test; the large-field torus weights favor the bound, not a violation.",
    "compute": "For the parabolic P with derived Levi SL₂(q), form the fixed-line character Ind_P^G(1) from Malle's generic table. In the relative dihedral Weyl group, take the two linear characters trivial on the Levi reflection and all three degree-two characters, each once. Check that the five corresponding rows sum at the identity to (q²+1)(q³+1)(q⁶+1), distinguishing the intended parabolic. For each class where the sum vanishes, add the reciprocal centralizer order, weighted by the number of classes represented.",
    "progress_signal": "At q = 8, the zero columns and their weights give an exact fraction a/b; only 325a < 89b is a hit. The same rows can settle further parameters by tracking zeros after substituting q = 2u², u = 2^m."
  },
  {
    "idea": "Test Sp(2m,2) on plus-type quadratic forms, first at m = 4, then at m = 8,16,… .",
    "why": "The first action has degree only 136. Its prime-order derangements have mass 2/17, so composite orders are decisive; counting only the order-17 classes cannot answer the question.",
    "compute": "At m = 4 use the class fusion O⁺(8,2) → Sp(8,2). For larger m fix a minus form Q and put K = O(Q). For h in K let F = ker(h−1). Double counting fixed minus forms gives δ = E_K[2^(−dim F) · 1{Q vanishes on F}]: the fixed refinements are indexed by F, and one is plus exactly when Q(v) = 1 for some v in F. Evaluate by subspace Möbius inversion, grouping subspaces by K-isometry type.",
    "progress_signal": "The degree-136 fusion gives a complete missed-class certificate and a check on the inversion before increasing rank. Compare the full mass, not 2/17, with 89/325."
  },
  {
    "idea": "Test PΩ⁺(2m,q) on one family of maximal totally singular spaces, starting at (m,q) = (5,2).",
    "why": "The (3,2) action gives the near miss 13/45. Rank three need not be scanned: by D₃ = A₃ these are projective point or dual-point actions of PSL₄(q), and the projective-point family already has lower bound 2/7.",
    "compute": "For odd m and even q, enumerate semisimple rational canonical forms A in GL_m(q). Embed them as diag(A,A^(−T)) in the Levi of the chosen generator stabilizer and deduplicate by conjugacy in G, not in the full orthogonal group. For each resulting class let c be its G-centralizer order and c₂ its 2-part. Sum c₂²/c to obtain the fixed-point-positive proportion F. This includes mixed elements: the connected semisimple centralizer has c₂² unipotents, each conjugate into its parabolic intersection.",
    "progress_signal": "Recover F = 32/45 at (3,2). At a new parameter, the distinct Levi-fused classes and their centralizer orders certify a counterexample exactly when 325F > 236."
  },
  {
    "idea": "Sweep PSU_n(2) on totally singular lines for n = 9,12,15,… using determinant-marked coefficients.",
    "why": "Many ranks can be tested cheaply, but the first simple case n = 6 gives 4453/10395, well above the threshold. The value 1/9 at n = 3 is not evidence from a simple group.",
    "compute": "Work modulo t³−1, where t records determinant. Set A(u) = Σ a_j u^j with a₀ = 1 and a_j/a_(j−1) = 2^(j−1)/(2^j−(−1)^j). Set T = 1+(1+t+t²)u/(3(1−u)). Compute δ = 3[u^n t⁰] T ∏_{e=0}² (1+t^e u/3)/A(t^e u), truncating at the largest requested n. Each replacement restricts one scalar eigenvalue to multiplicity at most one, exactly the condition that no singular line is fixed.",
    "progress_signal": "Reproduce 4453/10395 at n = 6 before reading the n = 9 coefficient. A certificate needs the explicit rank and reduced fraction a/b with 325a < 89b after determinant-one extraction."
  },
  {
    "idea": "Close the alternating-group proposals rather than scanning their parameters.",
    "why": "The supplied k-subset bound δ ≥ 1/3 already excludes that family. The triple-partition proposal also admits a uniform exclusion: one or two fixed letters and no 2-cycle force a derangement, since a fixed letter's triple must itself be fixed.",
    "compute": "For n = 3m ≥ 15, prescribe exactly t = 1 or 2 fixed letters and forbid 1- and 2-cycles on the remainder. For a uniform even remainder, fifth-order Bonferroni bounds the probability of avoiding those cycles below by Σ_{i=0}⁵ (−3/2)^i/i! = 269/1280. The intersection sums are exact: five prescribed cycles use at most ten letters, leaving at least two to balance parity. The two fixed-letter counts have weights 1 and 1/2, giving δ ≥ 807/2560.",
    "progress_signal": "The remaining degrees also clear the threshold: δ = 2/5 at n = 6 and 227/560 at n = 9. At n = 12 the disjoint 7-cycle and 11-cycle events alone give δ ≥ 1/7 + 2/11 = 25/77. No triple-partition parameter remains open."
  }
]
