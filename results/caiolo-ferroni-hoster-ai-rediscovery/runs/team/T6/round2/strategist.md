[
  {
    "id": "H1",
    "idea": "Intersect two transverse pencil restrictions. In PG(r−1,q), retain exactly the points for which [x₁:x₂] belongs to A and [x₃:x₄] belongs to B, excluding zero coordinate pairs. Vary A and B independently.",
    "why": "Each pair of retained directions contributes q−1 projected points. Changing A therefore changes how many points are removed by changing B. This interaction is absent from the one-pencil family, whose Γ was affine in a single parameter.",
    "compute": "Test r=5,6 and q=3,5,7, with 2≤|A|,|B|≤q, modulo independent PGL(2,q) actions and swapping A,B. Work in the projection onto the first four coordinates. A nonempty flat has type (W,d), where W is spanned by retained projected points and d is the dimension of its span in the projection kernel. Inside this flat, a fixed nonzero retained span W′≤W has Gaussian(d,e;q)·q^((d−e)dim W′) subflats of type (W′,e). Count the bottom once. Use these counts in Theorem 4.9 to obtain Γ=a+bt+ct².",
    "progress_signal": "Report the maximum exact ratio 4ac/b² and its direction sets. A ratio above 1 gives a hit: publish the point-selection parameters, the expanded H* independently computed by Propositions 4.6–4.7, and the negative integer b²−4ac. A maximum at most 1 excludes this grid."
  },
  {
    "id": "H2",
    "idea": "Fix the lower flats of a nonpaving matroid and search all compatible choices of hyperplanes by exact cover, rather than restricting to representable examples.",
    "why": "The paper’s rank-6 nonmatroid example has Γ=4+19t+23t² and discriminant −7. Only its coefficient imbalance needs to be reproduced, not its poset. If M is an erection of N and A_K denotes the γ-polynomial of the dual right augmented polynomial of K, grouping flags in Theorem 4.9 by their last hyperplane gives Γ_M=Σ_H A_(N|H)−A_N. Thus every candidate hyperplane has a precomputable contribution.",
    "compute": "Take N to be the rank-(r−1) truncation of Fano ⊕ U_{2,m} ⊕ U_{k,k}, with r=5,6, m=3,4 and k=1,2. Enumerate proper spanning blocks H containing cl_N(X) for every X⊆H of rank at most r−2. Select blocks covering each basis of N exactly once: this is the erection criterion. For Γ_M=a+bt+ct² require c≥1. Whenever a cover gives b²≥4ac, set s=−b/(2c) and add the linear cut Γ_M(s)>0 at that fixed rational s. Every counterexample satisfies the cut; the rejected cover does not.",
    "progress_signal": "A cover with b²<4ac supplies an explicit matroid: publish its hyperplane list, H* recomputed from the flat recursion, and the integer discriminant. Exact-cover infeasibility after these cuts rules out every erection of that seed, representable or not."
  },
  {
    "id": "H3",
    "idea": "Take the matroid 2-sum of PG(u−1,q) and PG(v−1,Q) along a marked point, allowing the two field sizes to differ arbitrarily. Target ranks 7 and 8, where Γ can be cubic.",
    "why": "The 2-sum rank drops by one precisely when both component spans contain the marked point. Flags reaching that point early and late consequently receive different weights as Q grows with q fixed. Real-rootedness of the factors does not decide whether two cubic roots collide.",
    "compute": "Use (u,v)=(3,5),(4,4),(4,5) and q=2,3,8,31; leave Q indeterminate. Classify each component span by vector dimension and whether it contains the marked point p, omitting the span of p alone because p is deleted. Flat pairs either have matching p-membership or have a zero span opposite a span containing p. Count nested pairs by Gaussian binomials in Propositions 4.6–4.7. Compute the cubic discriminant as a polynomial in Q and isolate its sign intervals on Q≥2 by exact Sturm arithmetic, checking degree drops separately.",
    "progress_signal": "A negative-discriminant interval containing a prime power gives explicit 2-sum parameters; record the expanded H* and the specialized negative cubic discriminant. Conversely, nonnegativity on the whole half-line, with degree drops checked, certifies an infinite family rather than a finite grid. The evidence so far favors the conjecture without settling it."
  }
]
