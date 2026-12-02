{
  "action": "swarm",
  "reason": "Search both small matroids and structured families with large parameters. An exact recurrence lets both searches use the same test without computing every interval’s Möbius function.",
  "hypothesis": {
    "idea": "Prioritize truncations of direct sums of long lines, especially lines of unequal sizes: truncation couples flats whose multiplicities grow at different rates. Independently test projective geometries and their truncations as a symmetric control, and small graphic matroids as a search outside those families.",
    "why": "The line lengths can vary independently while the flats remain easy to count by type. Ranks 5 and 6 are useful first targets: after removing the forced factor 1+x in rank 6, the reciprocal quartic reduces to a quadratic in x+1/x. A negative discriminant immediately certifies nonreal zeros.",
    "compute": "Write Z_a(s,t)=a^rk(s,t). The twisted kernel is K=Z_{-x}^{-1} Z_{-1}, so ((Z_{-1}-x Z_{-x})/(1-x)) H*=Z_{-x}. Fix the top t, set h(t)=1, and compute downward: h(s)=(-x)^d−Σ_{s<w≤t}(-1)^k(1+x+⋯+x^k)h(w), where d=rk(s,t) and k=rk(s,w). Group by flat type for the structured families. Start with rank-5 and rank-6 truncations of U_{2,a}⊕U_{2,b}⊕U_{2,c}⊕U_{2,e}, testing balanced lengths and (a,b,c,e)=(2,2,n,n²). Use exact square-free Sturm counts at higher ranks. Recompute any hit directly from the stated Möbius and reduced-kernel definitions before accepting it."
  }
}
