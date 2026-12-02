{
  "found": true,
  "label": "Conjecture 6.1",
  "original_statement": "Let (Γ, ∆) be an admissible Dynkin biagram with r vertices. The number of Γ-mutations in one period is the number of roots in the root systems associated to each Γ-component, totaling to hΓ · r. Similarly, the number of ∆-mutations in one period is the total number of roots in the root systems associated to each ∆-component, h∆ · r.",
  "hypotheses": [
    "Definition 2.1. A labeled seed in field F is a pair (x, B) where\n• x = (x₁, . . . , xₙ) is an n-tuple of elements in F forming a free generating set; that is, x₁, . . . , xₙ are algebraically independent, and F = C(x₁, . . . , xₙ),\n• B = (bᵢⱼ) is an n × n skew-symmetrizable integer matrix.",
    "We use the following notation:\n• x is the (labeled) cluster of this seed (x, B),\n• the elements x₁, . . . , xₙ are its cluster variables,\n• B is the exchange matrix, also known as the B-matrix.",
    "An n × n matrix B is skew-symmetrizable if there exists some c ∈ Rⁿ₍>0₎ such that ∀i, j ∈ [n], cᵢ bᵢⱼ = −cⱼ bⱼᵢ.",
    "An n × n matrix B is bipartite if there exists a coloring ϵ : [n] → {◦, •} of [n] such that for all i, j of the same color, bᵢⱼ = bⱼᵢ = 0. It is well known that mutation is a local move, so mutations µᵢ and µⱼ commute if bᵢⱼ = bⱼᵢ = 0. Thus in a bipartite matrix, we may define the bipartite mutations µ◦ and µ• as the combined mutation at all white vertices and all black vertices, respectively. We say a bipartite matrix B is recurrent if µ◦(B) = µ•(B) = −B. In particular, µ◦ µ•(B) = B. A bipartite recurrent matrix B is Zamolodchikov periodic if the sequence of mutations µ◦ µ• µ◦ µ• . . . acting on the seed is periodic.",
    "It is worth noting that the different Zamolodchikov periodic B-matrices do not necessarily generate distinct cluster algebras.",
    "A Dynkin biagram is a tuple (Γ, ∆) of two (not necessarily irreducible) n × n Coxeter adjacency matrices such that their sum B = Γ + ∆ is bipartite and Γ, ∆ share no nonzero entries. The dual of a Dynkin biagram (Γ, ∆), denoted (Γ, ∆)∗, is defined to be (∆, Γ). Finally, a Dynkin biagram (Γ, ∆) is admissible if the associated Cartan matrices CΓ = 2I − Γ and C∆ = 2I − ∆ commute, or equivalently if Γ and ∆ commute.",
    "In this paper, we depict Dynkin biagrams as a union of red Dynkin diagram components associated to Γ connected by blue Dynkin diagram components associated to ∆.",
    "Throughout the paper, we often use these matrices as unsigned matrices, so we define the matrices Γ = (Γᵢⱼ) and ∆ = (∆ᵢⱼ) by Γᵢⱼ := |Γ̃ᵢⱼ|, ∆ᵢⱼ := |∆̃ᵢⱼ| for all i, j ∈ [n].",
    "Notice this is consistent with directing red edges ◦ → •, and blue edges • → ◦.",
    "Corollary 3.15. In a connected admissible Dynkin biagram (Γ, ∆), all irreducible components of Γ (resp., ∆) have the same Coxeter number hΓ (resp., h∆).",
    "Let x = (x₁, . . . , xₙ), and let Q(x) be the field of rational functions in these variables. The T-system associated with B is a family Tₖ(t) of elements of Q(x) satisfying the following relations for all k ∈ [n] and all t ∈ Z: Tₖ(t + 1)Tₖ(t − 1) = ∏ᵢ Tᵢ(t)^{Γᵢₖ} + ∏ⱼ Tⱼ(t)^{∆ⱼₖ}.",
    "From now on, assume that the T-system is defined only for k ∈ [n] and t ∈ Z such that\n(2.2) ϵₖ = ◦ and t ≡ 0 (mod 2) or ϵₖ = • and t ≡ 1 (mod 2).\nThe T-system is set to the following initial conditions:\nTₖ(0) = xₖ and Tₖ(1) = xₖ, for all k satisfying (2.2).",
    "We say the T-system is periodic if there exists some positive integer N such that Tₖ(t + 2N) = Tₖ(t) for all k ∈ [n], t ∈ Z. The period is the smallest such N.",
    "Definition 2.5. A bipartite recurrent B-matrix is Zamolodchikov periodic if its associated T-system is periodic.",
    "Let λ ∈ Rⁿ be a labeling of the n indices. The tropical T-system t^λ associated with B is a family tₖ^λ(t) ∈ R of real numbers satisfying the following relations for all k ∈ [n] and all t ∈ Z:\ntₖ^λ(t + 1) + tₖ^λ(t − 1) = max(∑ᵢ Γᵢₖ tᵢ^λ(t), ∑ⱼ ∆ⱼₖ tⱼ^λ(t)).\nAgain, we only consider the subsystem defined for k ∈ [n] and t ∈ Z satisfying (2.2). The tropical T-system is set to the following initial conditions:\ntₖ^λ(0) = λₖ and tₖ^λ(1) = λₖ, for all k satisfying (2.2).",
    "We say the associated tropical T-system t^λ is periodic if there exists a positive integer N such that tₖ^λ(t + 2N) = tₖ^λ(t) for all k ∈ [n], t ∈ Z.",
    "Theorem 4.1. Let B = Γ̃ + ∆̃ be a bipartite recurrent B-matrix. The following are equivalent:\n(1) (Γ, ∆) is an admissible Dynkin biagram.\n(2) B has a strictly subadditive labeling.\n(3) B has a fixed point labeling.\n(4) The tropical T-system associated with B is periodic for any initial labeling λ ∈ Rⁿ.\n(5) The T-system associated with B is periodic.",
    "Corollary 4.13. The tropical T-system associated to an admissible Dynkin biagram (Γ, ∆) is periodic, with period dividing hΓ + h∆.",
    "In [GP19], Galashin–Pylyavskyy show that the period for twists Γ × Γ is hΓ when hΓ is even.",
    "Let B be a Zamolodchikov periodic B-matrix, and let tᵢ^λ be its corresponding tropical T-system.",
    "For a generic initial labeling λ ∈ Rⁿ, we can color this mutation either red or blue, depending on the evaluation of the max function. If the maximum is ∑ᵢ Γᵢₖ tᵢ^λ(t), then we call this a Γ-mutation, and color it red. Otherwise if the maximum is ∑ⱼ ∆ⱼₖ tⱼ^λ(t), then we call this a ∆-mutation, and color it blue.",
    "Recall that the number of roots in a root system is h · r, where h is the Coxeter number and r is the rank. If we color mutations for one period hΓ + h∆ in the tropical T-system, we observe an interesting pattern:",
    "The Coxeter numbers of each are hΓ = 4 and h∆ = 3, respectively. So, the length of one period is hΓ + h∆ = 7. In the tropical T-system, this corresponds to iterating t by 14 time steps, as each time step only mutates half of the vertices.",
    "In fact, one can visualize the space of all initial labelings λ ∈ Rʳ as partitioned into chambers based on the sequence of colored mutations λ produces in one period. Going from one chamber to another involves crossing a linear wall which swaps some number of red and blue mutations in the period.",
    "This conjecture has been verified by SageMath on all non-ADE families in Theorem 3.6 for small n, as well as all infinite ADE families for n ≤ 10."
  ],
  "differences": [
    {
      "what": "(A) says “one period” without specifying the counting window. Immediately before Conjecture 6.1, (B) specifies H = hΓ + h∆, even though its earlier definition of “the period” uses the least return time.",
      "matters": true,
      "why": "The original counts H complete two-color rounds, i.e. 2H time steps and nH individual mutations. A least τ-orbit of length P can be shorter: it must be traversed H/P times. A deficit obtained by counting just P rounds, H single-color steps, or a return only up to relabeling need not refute (B). The return identity quoted in (A) does not assert minimality."
    },
    {
      "what": "(B) introduces the count only for a generic initial labeling. (A) explains strict comparisons and walls, but its displayed conjecture does not restrict λ, and its homomesy definition ranges over every orbit in S.",
      "matters": true,
      "why": "Genericity concerns every comparison along the belt, not just the first one. A wall orbit with a tie, including λ = 0, is not a test of (B), whether ties are left uncolored or assigned a color. On a tie-free orbit the two color rules agree."
    },
    {
      "what": "(A)'s general seed notation allows frozen variables xₙ₊₁, …, xₘ; (B)'s seed has just n variables, all mutable, and no coefficient terms in either exchange monomial.",
      "matters": true,
      "why": "A failure caused by frozen contributions to a tropical comparison, or by including frozen vertices in the count, does not refute (B). With trivial coefficients as noted in (A), r in (B) is exactly the mutable rank n in (A), not m."
    },
    {
      "what": "(A)'s tropical-periodicity passage can be read as declaring B periodic from the periodicity of one t^λ. (B) defines the matrix property using the ordinary T-system, equivalently tropical periodicity for every initial labeling.",
      "matters": true,
      "why": "A periodic trajectory does not establish that the matrix is in the conjectured class: the zero tropical trajectory is fixed even for nonperiodic dynamics. A counterexample on a matrix admitted only by this one-label test does not refute (B)."
    },
    {
      "what": "(A) invokes one “associated Coxeter number to Γ” without explaining its meaning for reducible diagrams. (B) uses the common Coxeter number of the components in each direction.",
      "matters": true,
      "why": "Neither Conjecture 6.1 nor the definition of biagram explicitly requires connectedness. Corollary 3.15 guarantees common numbers when the union is connected; it does not require Γ or ∆ separately to be connected. For disconnected summands with different Coxeter data, (B) supplies no single global H. Choosing an lcm or one component's h and using it for the whole union does not test the original normalization."
    },
    {
      "what": "(A) calls the object a periodic cluster algebra; (B) specifies an admissible Dynkin biagram, hence a particular periodic B-matrix and belt.",
      "matters": false,
      "why": "Once the coefficient-free periodic pair (Γ, Δ) in (A) is fixed, Theorem 4.1 identifies the two descriptions. The belt is not an invariant of the abstract algebra: replacing its seed by a different one while retaining the old Coxeter data is not a counterexample for the specified pair."
    },
    {
      "what": "(A) introduces its color statistic for a tensor product and quotes a return theorem for simply-laced tensor factors. (B) defines the colors for all admissible finite Dynkin biagrams, including non-tensor products and non-simply-laced types.",
      "matters": false,
      "why": "The tensor-product discussion is a special case, not an enlargement of (B)'s domain. A genuine counterexample there still refutes (B). In both texts red is the unsigned Γ-column sum and blue the unsigned Δ-column sum; these are not the black and white vertex classes."
    },
    {
      "what": "(A) explicitly applies τ black first and white second. From the shared staggered initial conditions, the first forward update in increasing t in (B) produces white values at t = 2, then black values at t = 3.",
      "matters": false,
      "why": "With Γ and Δ fixed, reversing the two involutive color sweeps traverses the belt backwards. Undoing a vertex mutation compares the same unchanged neighbor sums. This changes neither color total over the full window; the recurrence, time parity and initial labels themselves agree."
    },
    {
      "what": "(A) states only the red total. (B) identifies it as the sum of the numbers of roots of the Γ-components and states the analogous blue total for ∆.",
      "matters": false,
      "why": "A failure of the red equality under the original hypotheses directly refutes its first clause. Moreover, on a generic orbit all nH mutations have exactly one color, so the blue total is nH − nhΓ = nh∆. The root counts include all roots, not just positive roots."
    },
    {
      "what": "(A) introduces an orbit average of f, whereas (B) states a count of individual mutations.",
      "matters": false,
      "why": "On generic orbits, with the normalization above, these are equivalent: the conjectured average of f per τ-round is nhΓ/H, not nhΓ. Thus the red sum on a least orbit of length P is PnhΓ/H. Extending the average to wall orbits is the separate genericity difference."
    },
    {
      "what": "Conjecture 1.2 in (A) is Conjecture 6.1 in (B); its rank n replaces the vertex count r.",
      "matters": false,
      "why": "There is no additional numerical rank range in Conjecture 6.1. “Small n” and n ≤ 10 describe computations, not hypotheses; n ≥ 2 belongs to the separate Conjecture 6.3."
    }
  ],
  "corrected_statement": "Let (Γ, Δ) be an admissible Dynkin biagram on n mutable vertices, with its coefficient-free bipartite recurrent seed. Let hΓ and hΔ be the common Coxeter numbers of the Γ-components and of the Δ-components, respectively, as guaranteed when the union is connected. For every generic λ ∈ ℝⁿ, count individual mutations over hΓ + hΔ applications of τ, repeating a shorter orbit as necessary. The number of red mutations is the sum of the numbers of roots of the Γ-components, nhΓ; the number of blue mutations is the corresponding sum for the Δ-components, nhΔ. For disconnected summands without common Coxeter data, this normalization makes sense on each connected summand with its own rank and counting window, not with a single unspecified global Coxeter number."
}
