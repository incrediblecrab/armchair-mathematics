[
  {
    "idea": "Turn quartic Boolean realizability into an exact short-vector problem, without searching truth tables.",
    "why": "Fix allowed masks I and write a_S = 8 f̂(S), integral by quartic granularity and zero outside I. Impose Σa_S ≡ 8 mod 16 and, for every T with 1 ≤ |T| ≤ 3, Σ_{S⊇T}a_S ≡ 0 mod 2^(4−|T|). Expanding χ_S(x) = ∏_{i∈S}(1−2x_i) shows these congruences are equivalent to F(x) = Σa_Sχ_S(x) ≡ 8 mod 16 everywhere. Now Σa_S² ≤ 64 suffices for Booleanity: every F(x)² is at least 64, while Parseval says its average is at most 64. Thus F/8 is Boolean, not merely a relaxed spectrum.",
    "compute": "Start at n=7 with three distinct weights r_i in {2,3,4}. For each occurring cost D below (E|Σr_iX_i|)², take I = {S : |S| ≤ 4 and Σ_{i∈S}r_i² ≤ D}. Solve the congruences and norm bound with the integer objective Σr_i a_{ {i} } ≥ floor(8√D)+1. Encode each square by a table on integers from −8 to 8.",
    "progress_signal": "A feasible vector directly reconstructs a strict weighted witness. An exact infeasibility trace excludes the entire chosen support ideal. The first Lean target is the congruence-plus-norm equivalence, reusable across all the searches."
  },
  {
    "idea": "Prove the weighted inequality for Fourier supports admitting a low-cost tree decomposition, using a subcube partition rather than a query algorithm.",
    "why": "Let tree bags cover every nonzero mask, with the bags containing each coordinate connected. Across an edge, fixing the bag intersection makes f additive in the two exclusive sides. A Boolean additive function can vary on at most one side. Orient the edge toward that side, and toward a fixed root if neither varies. At a bag B, two active edges cannot point outward: fixing all of B preserves variation on each outward branch, but each edge says only its own branch varies. A constant tie likewise precludes an active outward edge. Hence each input has a unique sink. Being the sink depends only on x_B, and fixing a sink bag makes f constant.",
    "compute": "Formalize the additive split and sink rule first on a three-bag path, then on a finite tree. For the resulting sink-cylinder partition Π and score Z = Σr_iX_i, use total variance to show E[(E[Z|Π])²] = E[Σ_{i∈B_sink}r_i²]. Cauchy–Schwarz then bounds the squared objective by the maximum bag cost.",
    "progress_signal": "This gives a positive theorem for every gate whose maximal nonzero masks themselves form such a tree, irrespective of arity. More generally, a tree decomposition with every bag of cost ≤ D becomes a checkable exclusion certificate for a whole support ideal."
  },
  {
    "idea": "Search parity-corrected majorities: g(x) = Maj(x₁,…,xₙ, εχ_A(x), ηχ_B(x)) for odd n.",
    "why": "The two extra votes change ordinary majority only when |Σx_i|=1, the cheapest layer on which to lose singleton sum. Yet parity substitution can cancel high Fourier masks exactly. If c_j is the level-j coefficient of majority on n+2 bits, then ĝ(S) is the sum over u,v ∈ {0,1} of ε^uη^v c_{|S △ (uA) △ (vB)|+u+v}, where 0A is empty and 1A=A. Thus both the gain and every support cancellation are accessible in integer arithmetic.",
    "compute": "Run n=11,13,15. Up to permutation, enumerate only the four membership-class sizes for A and B and the four sign choices. Evaluate the alias formula once per vector of class intersection counts. Test L²>d first, then test strict weighted feasibility with one nonnegative weight per class: averaging weights within a class preserves the absolute-singleton objective and cannot increase maximum support cost.",
    "progress_signal": "A hit yields explicit parity checks, signs, and rational witness weights verifiable by a Walsh transform. Exact infeasibility in at most four weight variables would instead exclude this entire family at the tested arities, including nonmonotone and nonodd gates."
  }
]
