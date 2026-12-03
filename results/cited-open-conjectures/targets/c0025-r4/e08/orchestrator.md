{
  "action": "deepen",
  "reason": "The Tits line action attains equality. Its analogues at q=8 and 32 clear the bound, and three torus families could settle every q≥8 at once rather than testing only q=128.",
  "hypothesis": {
    "idea": "For G=²F₄(q), q=2^(2e+1)≥8, the line action has δ(G)≥225/703>89/325. Count derangements in cyclic maximal tori of orders m±=q²+q+1±(q+1)√(2q) and n=q²−q+1.",
    "why": "The line stabilizer has order q¹²(q²−1)(q−1). Both m± are coprime to this order since m+m−=q⁴−q²+1, and n has gcd exactly 3 with it. Thus every nonidentity element of either m± torus deranges, as does every element outside the order-3 subgroup of the n torus.",
    "compute": "Verify from the semisimple class data that the selected elements have their torus as centralizer and that the three torus normalizer indices [N_G(T):T] are 12,12,6. This is the essential no-double-counting check. Their exact combined mass is then (m+−1)/(12m+)+(m−−1)/(12m−)+(n−3)/(6n). Since √(2q)≤q/2, both m±≥37 and n≥57, giving at least 6/37+3/19=225/703."
  }
}
