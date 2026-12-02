{
  "action": "deepen",
  "reason": "The p+2 near miss belongs to a larger family that can be searched exactly across many primes. For p=3h+1, the graph (t,t^(1+h),t^(1+2h)) is linearly equivalent to the three-axis construction: its three nonzero cosets lie on independent rays (1,u,u²), where u=t^h. Varying the exponents retains the symmetry without requiring the points to lie on three lines.",
  "hypothesis": {
    "idea": "Test whether S(a,b)={(t,t^a,t^b): t∈F_p} ever determines at most p directions, for every prime 19≤p≤251 and 2≤a<b≤p−1.",
    "why": "Every graph has p points and is nonplanar: a plane equation would give a nonzero polynomial in the span of 1,t,t^a,t^b of degree below p vanishing at all p inputs. Multiplicative symmetry makes an exact direction count inexpensive.",
    "compute": "For each r∈F_p other than 1, set A=(1−r^a)/(1−r) and B=(1−r^b)/(1−r). Insert the orbit of (A,B) under (A,B)↦(g^(a−1)A,g^(b−1)B), with g primitive; skip an orbit if its representative is already marked. These are exactly the last two coordinates of normalized differences: every pair has parameters s,rs with s≠0, including r=0 for pairs through the origin. Reject as soon as the union exceeds p. For any survivor, independently enumerate all unordered pairs and output p,a,b, four affinely independent points, and the complete normalized direction set. Check the orbit count against p+2 for the known subfamily."
  }
}
