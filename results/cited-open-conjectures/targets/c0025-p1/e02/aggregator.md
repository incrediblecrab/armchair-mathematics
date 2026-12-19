[
  {
    "idea": "Test Ω_{2m+1}(3) on norm-one lines for Q=z²+Σxᵢyᵢ, starting at m=3 (degree 378).",
    "why": "This is the highest-priority unresolved target: one small action can be decided by class arithmetic. Every element has eigenvalue +1, but it fixes a point only if its +1 or −1 eigenspace represents 1. The logged subspace bounds do not test that condition.",
    "compute": "For each class representative g in the natural matrix representation, diagonalize Q on ker(g−I) and ker(g+I). Over F₃ a restriction represents 1 exactly when it has rank at least two or has rank one with square coefficient: even diag(2,2) represents 1. Sum 1/|C_G(g)| exactly over classes for which both restrictions fail.",
    "progress_signal": "A partial sum ≥89/325 excludes that rank. A full sum a/b with 325a<89b, accompanied by the retained classes and centralizer orders, certifies a counterexample."
  },
  {
    "idea": "Merge all PSU_n(q) nonsingular-line proposals into one determinant-filtered computation. Test (n,q)=(4,7) and (9,2) next.",
    "why": "Both parameters retain a nontrivial determinant constraint. The test must include mixed elements: a norm-one eigenvalue supplies a nonsingular eigenline exactly when it has a size-one Jordan block, not merely when it occurs.",
    "compute": "Work modulo t^(n+1). Give partition λ weight w=q^(−Σᵢ(λ′ᵢ)²)/∏ⱼ∏_{k=1}^{mⱼ}(1−(−q)^(−k)), where mⱼ counts parts of size j. Set R=(Σ_{m₁=0}w t^|λ|)/(Σ_all w t^|λ|), including the empty partition, and write log R=Σ bₖtᵏ. With h=q+1, δ is [tⁿ] of R^h/(1−t) + Σ_{d|gcd(n,h), d>1} φ(d) exp(h Σ_{d|k} bₖtᵏ). The divisor sum filters to determinant one; the scalar center fixes every line. All coefficients are rational.",
    "progress_signal": "Use the full proportions 5593/12672 at (5,2), 1764737/3870720 at (6,2), and 71/175 at (3,5) as checks, not new targets. All exceed the threshold; a small prime-order or regular-semisimple subtotal is not evidence of a violation."
  },
  {
    "idea": "Close PSL₆(q) on unordered 3+3 decompositions for q=3^(2r+1) with two disjoint class counts.",
    "why": "The Grassmannian exclusion does not transfer, because an element can swap summands. But a swapping matrix is similar to its negative, so its characteristic polynomial is even. This rules out swapping for two inexpensive families that already exceed the threshold.",
    "compute": "Count matrices with an irreducible quintic factor or a non-even irreducible quartic factor. Neither can preserve a 3-space decomposition termwise, and neither can swap: there is no room for the distinct sign-partner factor. Each specified degree-d factor has mass 1/(q^d−1) in SL₆, since its primary complement has positive dimension and surjective determinant. There are (q⁵−q)/5 quintics and (q⁴−q²)/4−(q²−1)/4 non-even quartics. The subtracted even quartics correspond to conjugate pairs of nonsquares in F_{q²}, via t↦t².",
    "progress_signal": "The certified subtotal is (q⁵−q)/(5(q⁵−1))+(q²−1)/(4(q²+1)). For q≥3 the terms are respectively greater than 1/6 and at least 1/5. Thus the whole proposed family is excluded without enumerating wreath-product classes."
  },
  {
    "idea": "Close the ³D₄(q) parabolic with derived Levi SL₂(q³) by adding a second torus to the order-13 argument.",
    "why": "The degree-819 case looks close only when one torus is counted. Two distinct Weyl types, each of weight 1/4, give a uniform exclusion. Torus averaging applies to the condition that the semisimple part misses P; every element with such a part is a derangement.",
    "compute": "The first torus has order N=q⁴−q²+1 coprime to |P|, giving (N−1)/(4N). For the second use −s₁τ, where τ cycles the outer nodes: negation preserves the Weyl centralizer of order four. The outer coroots give a signed 3-cycle of positive sign product and the quotient has sign −, so this torus has cyclic kernel of order q³−1 and cyclic quotient of order q+1. A fraction 1−gcd(2,q+1)/(q+1) of quotient elements have order not dividing q³−1, excluding the split Levi torus. In each such fibre at most q−1 lifts have order dividing the other Levi torus order L=(q−1)(q³+1), since gcd(L,q³−1)=q−1. Every remaining lift misses both Levi types.",
    "progress_signal": "The first contribution is at least 3/13. The second is at least (1/4)(1−gcd(2,q+1)/(q+1))(1−1/(q²+q+1)) ≥ 3/28. Their sum exceeds 89/325 for every q; at q=2 the sharper subtotal is 3/13+1/7=34/91. No full class fusion is needed."
  }
]
