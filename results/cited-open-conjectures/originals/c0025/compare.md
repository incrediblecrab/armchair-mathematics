{
  "found": true,
  "label": "Remark 3(c)",
  "original_statement": "We conjecture that ε = 89/325 is the optimal constant for all transitive groups with soluble point stabilisers. In fact, we speculate that this is the best possible constant in Theorem 1, without any additional assumptions.",
  "hypotheses": [
    "Let G be a finite transitive permutation group on a set Ω with |Ω| ⩾ 2 and point stabiliser H = Gα .",
    "Let G ⩽ Sym(Ω) be a finite transitive permutation group and recall that an element in G is a derangement if it has no fixed points on Ω.",
    "We write ∆(G) for the set of derangements in G (sometimes we will use ∆(G, Ω) or ∆(G, H), if we need to specify Ω or H).",
    "Let ∆(G) be the set of derangements in G and define δ(G) = |∆(G)|/|G|",
    "δ(G) = δ(G, Ω) = δ(G, H)",
    "which one can view as the probability that a uniformly random element in G has no fixed points.",
    "Theorem 1 (Fulman & Guralnick). There is an absolute constant ε > 0 such that δ(G) ⩾ ε for every finite simple transitive permutation group G.",
    "Throughout this paper, whenever we use the term “simple group”, we implicitly assume the group is non-abelian (and we adopt the notation for simple groups used in [57])."
  ],
  "differences": [
    {
      "what": "(A) includes finite abelian simple groups; (B) excludes them.",
      "matters": false,
      "why": "Such a group is cyclic of prime order p. In a faithful transitive action its point stabiliser is trivial, so exactly the p − 1 nonidentity elements are derangements. Thus δ(G) = (p − 1)/p ≥ 1/2 > 89/325."
    },
    {
      "what": "(B) requires |Ω| ⩾ 2; (A) only requires a nonempty domain and says it is usually finite.",
      "matters": false,
      "why": "A singleton admits only the trivial permutation group, which (A) excludes from the simple groups. An infinite domain is also impossible: transitivity makes it a single orbit of the finite group G, of size at most |G|."
    },
    {
      "what": "(A) asks whether 89/325 is a lower bound; (B) proposes it as the best possible absolute constant.",
      "matters": false,
      "why": "Theorem B already gives equality for the Tits group ²F₄(2)′ with point stabiliser 2².[2⁸].S₃. No larger constant can work, and any value below 89/325 would refute the proposed optimum."
    },
    {
      "what": "Question 2.24 restates the second sentence of Remark 3(c) as a question. The authors call the unrestricted claim a speculation and separately call the soluble-stabiliser claim a conjecture.",
      "matters": false,
      "why": "An insoluble point stabiliser would put a counterexample outside the first sentence, but not outside the second. The unrestricted speculation requires neither a soluble point stabiliser nor a primitive action."
    },
    {
      "what": "(A) spells out transitivity and writes only δ(G), whereas (B) also writes δ(G, Ω) or δ(G, H) to identify the action.",
      "matters": false,
      "why": "Both count fixed-point-free elements in the given faithful transitive action and divide by |G|. Neither averages over actions or conjugacy classes."
    }
  ],
  "corrected_statement": "The authors speculate that every finite non-abelian simple transitive permutation group G ≤ Sym(Ω) with |Ω| ≥ 2 satisfies δ(G) ≥ 89/325, with no restriction on the point stabiliser. The bound is best possible, since equality is already attained with a soluble point stabiliser."
}
