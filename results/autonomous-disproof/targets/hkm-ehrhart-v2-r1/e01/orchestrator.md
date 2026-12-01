{
  "action": "team",
  "reason": "Test three regimes in parallel: balanced bipartite graphs, graphs with one dominant part and many singleton parts, and graphs with several repeated medium-sized parts. Test (ii) even when (i) passes: two polynomials can each have all roots on R without interlacing.",
  "hypothesis": {
    "idea": "Search for a failure using exact lattice counts shared across all partitions of the same total size n.",
    "why": "For a zero-sum integer vector x, let r be its total positive mass and let p_j,q_j be the positive and absolute negative masses in part j. The minimum edge-transport cost is max(r,max_j(p_j+q_j)): cross-part shipments cost one, and max(0,max_j(p_j+q_j-r)) units are forced to travel within a part at cost two. Thus x belongs to sP exactly when r<=s and every p_j+q_j<=s. For r<=s, at most one part can violate its bound, so the corrections are additive.",
    "compute": "Set C_b(p,q)=[u^p v^q](1+u/(1-u)+v/(1-v))^b. For s=0,...,n-1 compute H(s)=sum_{r=0}^s [C_n(r,r)-sum_j sum_{0<=p,q<=r, p+q>s} C_{a_j}(p,q) C_{n-a_j}(r-p,r-q)]. Cache each correction by (n,a_j,s), interpolate exactly, and form Q(t)=i^{-(n-1)}H(-1/2+it). For (i), certify a real-root count deficit by square-free factorization and Sturm counts. For (ii), with Q for the larger graph and U for its prescribed deletion, seek a rational t with Q'(t)U(t)-Q(t)U'(t)<0. Both leading coefficients are positive, so that single exact sign disproves interlacing."
  }
}
