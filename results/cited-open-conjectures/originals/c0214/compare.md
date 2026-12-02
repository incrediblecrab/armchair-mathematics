{
  "found": true,
  "label": "Conjecture 7.10",
  "original_statement": "The order polynomial of shifted skew shapes λ/µ has nonnegative coefficients, i.e., |λ/µ|! · Ω(Qλ/µ ; t) ∈ Z≥0 [t].",
  "hypotheses": [
    "A partition λ with distinct parts λ1 > λ2 > · · · > λℓ is called strict.",
    "Given a strict partition λ, its shifted Young diagram is a Young diagram of λ where we indent each row one position to the right of the row above it.",
    "Given two strict partitions λ and µ such that the shifted Young diagram of µ is contained in the shifted Young diagram of λ, a shifted skew shape λ/µ is the set difference of shifted Young diagrams.",
    "A shifted plane partition of shifted skew shape λ/µ is a filling of the shifted Young diagram of λ/µ with nonnegative integers that is weakly decreasing along rows and columns.",
    "For t in Z≥0 , let ShPPλ/µ (t) be the number of shifted plane partitions of shifed skew shape λ/µ with entries 0, . . . , t.",
    "Let Qλ/µ be the underlying cell poset of a shifted skew shape λ/µ. Note that Ω(Qλ/µ ; t) = ShPPλ/µ (t − 1).",
    "Let P be a finite partially ordered set.",
    "Let P = (X, ⪯) be a partially ordered set and let |X| = n. Let O(P ; S) be the set of order preserving maps f : X → S. The order polynomial of P is the unique polynomial Ω(P ; t) ∈ Q[t] such that\n\nΩ(P ; t) := #{f : X → {1, . . . , t} : f (x) ≤ f (y) if x ⪯ y} = #O(P ; {1, . . . , t}),\n\nfor each positive integer t.",
    "If P = ∅ then we set Ω(P ; t) = 1. Note that when P is not the empty poset, we have that Ω(P ; 0) = 0.",
    "Finally, observe that n! · Ω(P ; t) ∈ Z[t] for every poset P ."
  ],
  "differences": [
    {
      "what": "(A) uses weakly increasing fillings; (B) uses weakly decreasing fillings.",
      "matters": false,
      "why": "For each positive integer t, replacing every entry a by t − 1 − a reverses both inequalities and preserves the alphabet {0, …, t − 1}. This is a bijection on the same shape."
    },
    {
      "what": "(A) uses ShPP for a set and takes its cardinality. (B) uses ShPP for the count and states the conjecture for the order polynomial Ω.",
      "matters": false,
      "why": "Both use the bound t − 1, not t. Adding 1 to each entry of a decreasing filling gives an order-preserving map to {1, …, t}. The counts therefore agree for every positive integer t and define the same polynomial in the single variable t."
    },
    {
      "what": "(A) asks for nonnegative rational coefficients without scaling; (B) asks for nonnegative integer coefficients after multiplication by |λ/µ|!.",
      "matters": false,
      "why": "The cell poset has n = |λ/µ| elements, so n! already clears all coefficient denominators. Since n! is positive, a negative coefficient in (A) remains negative in (B)."
    },
    {
      "what": "(A) describes containment using ordinary Young diagrams and gives coordinates for the shift; (B) requires containment of the shifted diagrams directly.",
      "matters": false,
      "why": "Shifting row i of both diagrams by i − 1 preserves containment and set difference. Thus both quantify over the same pairs of strict partitions. The staircase δ in (A) imposes no fixed bound, and size ≤ 15 in (B) is the range of a computation, not of the conjecture. Neither statement requires connectedness or genericity."
    }
  ],
  "corrected_statement": ""
}
