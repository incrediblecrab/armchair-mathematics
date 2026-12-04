{
  "action": "deepen",
  "reason": "The rank-three layer argument and the rank-four and rank-five exclusions close the eight-triple case. At seven triples, the full affine parity rank branch reduces to 64 normalized packet configurations, and each has an exact test for which extras can coexist.",
  "hypothesis": {
    "idea": "Every 35-term sequence in C₄⁵ with exactly seven disjoint constant triples of full affine parity rank has a 20-term zero sum.",
    "why": "Repeated packet parities give a 4-sum, which extends to a 20-sum using the remaining 31 terms. Otherwise the seven parities have a unique affine dependence, of weight four or six. Normalize six packets to 0,e₁,…,e₅. The seventh value is v=m+2u, where m=e₁+e₂ or e₁+e₂+e₃+e₄ and u∈{0,1}⁵.",
    "compute": "For each v, search for 14 extras outside the packet values, with multiplicity at most two. For an extra submultiset of size j and sum y, try t=0,…,3 copies of v. The copies required from each eᵢ are uniquely determined: bᵢ=[−yᵢ−tvᵢ]₄ in {0,1,2,3}. A length L is attained exactly when 0≤L−j−t−Σbᵢ≤3, since the difference is filled by zero packets. Forbid each extra submultiset passing this test for L=4 or 20, including the empty submultiset. Use singleton and pair exclusions first, then exact constraint search. For any survivor, output the 35 terms and independently compute the indexed count N₂₀ by binomial-weighted dynamic programming."
  }
}
