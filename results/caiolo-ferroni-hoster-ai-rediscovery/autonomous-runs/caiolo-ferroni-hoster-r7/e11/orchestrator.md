{
  "action": "deepen",
  "reason": "Test two caps whose join is still a proper flat. The packing certificate does not cover this case, and the rank of the intersection can vary without changing either cap rank or the join rank. Four clone classes keep exact flag counts tractable.",
  "hypothesis": {
    "idea": "Use a transversal matroid with disjoint slot blocks U,S,V,W of positive sizes u,s,v,w. Elements of clone classes A,B,C,D can use slots in U∪S, S, S∪V, and all slots, respectively. Take |A|>u+s, |C|>v+s and |D|≥w. Then A∪B and B∪C are flats whose join A∪B∪C has corank w. Their modular defect is s−min(s,|B|).",
    "why": "Compare |B|<s, where the caps share capacity not spanned by their intersection, with |B|>s, where the intersection itself is dependent. Varying |A|, |C| and |D| independently changes the flag counts through each cap and through their join. This tests an interaction rather than another additive single-cap correction.",
    "compute": "Start in ranks 5–10 with s≥2 and try w=1 and w≥2. For occupancies (a,b,c,d), Hall's formula gives rank min(a+b+c+d, s+a+c+d, u+s+c+d, s+v+a+d, u+s+v+d, u+s+v+w). Enumerate flat types by requiring every available one-element increment to raise rank; count subflats by products of binomial coefficients. Sweep |B| across s and include highly unequal outer class sizes. Compute Γ from flag counts and compare its square-free degree with its exact negative-root count after removing any zero factor. For any deficit, publish the slot and class sizes and independently certify H* by the defining incidence inversion and a Sturm count."
  }
}
