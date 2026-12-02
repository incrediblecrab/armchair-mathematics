{
  "action": "team",
  "reason": "Test (ii) independently of (i): two polynomials can each have all roots on R and still fail to interlace. An exact lattice-count formula lets all three searches reuse the same computations.",
  "hypothesis": {
    "idea": "Search three regimes in parallel: all partitions with at most 24 vertices for a small obstruction; larger balanced types (a,a) and (a,a,a) where deleting one vertex breaks symmetry; and types (a,b,1,...,1) where the two large parts and the number of singletons vary independently.",
    "why": "For a zero-sum integer vector let m be its total positive mass and L_j its absolute mass in part j. Its minimum transport cost along graph edges is max(m,max_j L_j): at most one part has L_j>m, and exactly max(0,max_j L_j-m) units require a two-edge route. Thus membership in sP is equivalent to m<=s and every L_j<=s. Among vectors with m<=s, violations by different parts are disjoint.",
    "compute": "Set A_b(p,q)=[u^p v^q](1+u/(1-u)+v/(1-v))^b. For each m=0,...,s start with A_n(m,m); for each part of size b subtract the sum of A_b(p,q)A_{n-b}(m-p,m-q) over 0<=p,q<=m with p+q>s. Sum over m and interpolate H from s=0,...,n-1. For each deletion pair transform each polynomial to i^(-deg H)H(-1/2+it). Use exact Sturm isolation with multiplicities to certify either a real-root count deficit or a rational cut at which the larger-degree polynomial's cumulative root count minus the smaller's is outside {0,1}."
  }
}
