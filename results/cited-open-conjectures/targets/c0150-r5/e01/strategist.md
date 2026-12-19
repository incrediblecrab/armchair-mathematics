[
  {
    "idea": "Search every unlabeled tree on 18, 19, and 20 vertices, the first three orders beyond the paper’s verified range. Do not prefilter by finite-color specialization.",
    "why": "Different orders cannot collide. By inclusion–exclusion, S_T = ps(X_T) is the sum over A⊆E of (−1)^|A| times the product of 1/(1−q^|C|) over components C of (V,A). Only A=∅ has a pole of order n=|V| at q=1.",
    "compute": "Stream one order per run with gentreeg. For a rooted subtree, let F(z) be its coloring sum conditional on root color c, with z=q^c. Define L(z^k)=1/(1−q^k) linearly for k≥1. Then F(z)=z·∏ᵢ(L(Fᵢ)−Fᵢ(z)) over children, and S_T=L(F). Bucket trees by evaluations at q=3 and 9 modulo 998244353. On ties, rerun over Q(q) and compute P_T=D_n·S_T, where D_n=∏_{j=1}^n(1−q^j). Every inclusion–exclusion denominator divides D_n, so P_T is an integer polynomial of degree at most n(n−1)/2.",
    "progress_signal": "Two distinct canonical tree encodings and their common P_T coefficient vector certify a counterexample. If every bucket separates, that excludes the entire tested order, not just a sample."
  },
  {
    "idea": "Look for a branch exchange across a central edge in noncaterpillars on 21–34 vertices: compare AC|BD with AD|BC, where each side is a new vertex joined to the roots of its two named branches, and | joins the new vertices.",
    "why": "Write M_AC for the stable specialization of the single side AC. Joining the sides forbids equal colors at their new vertices. That equal-color contribution is identical before and after the exchange, so the exact difference is M_AC·M_BD−M_AD·M_BC. A zero determinant suffices even if all four side invariants differ.",
    "compute": "Precompute M for pairs from the 200 rooted tree shapes of sizes 1–8 using the rooted recurrence above. For each distinct A,B, bucket C by M_AC/M_BC at the two field points; handle zero denominators by direct cross-products. For each surviving C,D, check the order, discard caterpillars and isomorphic outputs, and evaluate the determinant over Q(q). This takes cubic rather than quartic screening time in the number of shapes.",
    "progress_signal": "Four rooted tree encodings, distinct canonical encodings of the assembled trees, and four exact rational functions satisfying the product identity certify a hit. Equal modular ratios alone do not."
  },
  {
    "idea": "Test caterpillar pairs whose spanning forests already agree whenever all leaf edges are retained. Let v^{⊙r} join r copies of a composition v by adding the touching endpoint parts; let · concatenate without adding. Compare α=v^{⊙a}·v^{⊙b} with β=(rev v)^{⊙a}·(rev v)^{⊙b}. Start with a=1, b=4, v=(3,4), giving 35 vertices.",
    "why": "With all leaf edges retained, cutting the junction lets each run be reversed independently. Keeping the junction instead gives the coarsenings of v^{⊙(a+b)}, reversible as a whole. Thus the two trees have exactly the same component-size distribution in this sector. The question is whether the remaining terms, with detached leaves, cancel after stable specialization.",
    "compute": "Take 1≤a<b≤5 and v=(c,d) or (c,e,d), with 2≤c<d≤6, 1≤e≤4, and 35≤n=(a+b)·sum(v)≤60. For each contiguous spine block of k vertices carrying h leaves, its inclusion–exclusion weight is W=(−1)^(k−1)·Σ_{j=0}^h (−1)^j binom(h,j)(1−q)^(j−h)/(1−q^(k+j)), where j counts retained leaf edges. Sum products of W over spine segmentations by prefix dynamic programming. Use field evaluations to reject pairs and compute P_T exactly for survivors.",
    "progress_signal": "A differing residue rules out that parameter. A counterexample requires explicit a,b,v, β unequal to both α and its reversal, and a common exact P_T coefficient vector; the reversal check certifies nonisomorphism by Lemma 2.2."
  }
]
