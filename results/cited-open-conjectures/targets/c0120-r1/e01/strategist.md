[
  {
    "idea": "Test partially overlapping crossing intervals in an acyclic non-fan seed. In the nonagon with vertices 0 through 8, take the ordered zigzag triangulation T=(02,28,38,37,47,46) and M=p16^r p25^s p15^t.",
    "why": "The compatible diagonals 16 and 25 cross initial edges numbered [1,5] and [3,6], respectively. These intervals overlap without either containing the other; 15 crosses all six. This isolates a case where the fan proof's laminar coefficient count does not apply, without introducing any oriented triangle.",
    "compute": "Expand the three variables by Ptolemy (2.3) with boundary edges equal to 1. Cache sparse integer products for r,s≥1, t≥0, r+s+t≤8. For each of the six directions, group by the other five exponents and insert zeros at every missing interior index.",
    "progress_signal": "Record the smallest exact ratio a_q²/(a_(q−1)a_(q+1)) with positive denominator. A ratio below 1 certifies failure; also check for a valley a_v<min(a_u,a_w), u<v<w, which detects even a multi-index gap. Report the powers, direction, fixed exponents, indices and coefficients."
  },
  {
    "idea": "Test coefficient collisions in odd rank using the octagon seed (a,b,c,d,e)=(p02,p25,p05,p24,p57) and the compatible triangle product M=p13^r p16^s p36^t.",
    "why": "The grading (1,0,0,1,−1) leaves only b and c capable of nonconstant slices. Distinct choices already collide at r=s=t=1: in the three numerators below, cd·b·b² and bd·bc·b both contribute b³cd. Unequal powers test whether such collisions increase neighboring coefficients more than the middle one.",
    "compute": "Ptolemy gives p13=(d(b+c)+a(1+b))/(abd), p16=((1+c)(b+c)+ae)/(ace), and p36=((1+b)(b(1+c)+ae)+cde)/(bcde). Multiply the numerators for r,s,t≥1 with r+s+t≤12 and scan every b- and c-slice using exact integers. Translate any witness back by the displayed monomial denominators.",
    "progress_signal": "Look for three consecutive positive coefficients A,B,C with B²<AC, not merely a coefficient of multiplicity greater than one. Also test zero-filled slices for valleys. If neither occurs, the bounded family passes both definitions; the collision alone is not adverse evidence."
  },
  {
    "idea": "Test high powers on the first layer above a Newton-polytope face. Use the nonagon seed T=(02,24,04,46,06,68), whose two internal triangles share 04, and the compatible factors F=(p17,p35,p37). Take powers r given by permutations of (m,m,1), m=4,8,16,32.",
    "why": "Exactly one factor copy must supply the first unit of weight above the minimum. The coefficient is therefore a sum of contributions from different factors, potentially with different modes. Choosing a weight with w_j=0 makes the resulting calculation exact for an entire j-slice, not an approximation obtained by truncating that slice.",
    "compute": "Expand F by Ptolemy. For nonzero w in {−1,0,1}^6, let F_i,k retain terms of weight min(w·supp(F_i))+k. The first layer of the product is exactly Σ_i r_i F_i,1 F_i,0^(r_i−1) ∏_(h≠i) F_h,0^r_h. Keep weights with at most two terms in each F_i,0 so powers use binomial coefficients. Test up to 24 weights, prioritizing those where two summands contribute to the same slice at m=2. Scan directions j with w_j=0.",
    "progress_signal": "Different summand modes on one slice are a lead. A certificate requires a negative log-concavity difference or a strict valley after summing all contributions. Give w, r, j and the fixed Laurent exponents so the three witness coefficients can be recomputed from the layer formula."
  }
]
