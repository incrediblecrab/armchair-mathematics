{
  "action": "swarm",
  "reason": "Search both claims independently: a pair can fail to interlace even when both polynomials have all their roots on R. An exact lattice-count formula makes it possible to search all small partitions, then probe larger families without enumerating lattice points.",
  "hypothesis": {
    "idea": "Search every partition with at least two parts through N=20. In parallel, extend three families beyond that cutoff: balanced multipartite graphs, graphs with two unequal large parts, and graphs with one large part and many singletons.",
    "why": "For a zero-sum integer vector, let M be its total positive mass and let p_j,q_j be the positive and absolute negative masses in part j. Its minimum edge-transport cost is max(M,max_j(p_j+q_j)): a matching between positive and negative units can pair all but max(0,max_j(p_j+q_j-M)) units across distinct parts, and each remaining pair costs two edges. Thus membership in sP is exactly M<=s and p_j+q_j<=s for every j.",
    "compute": "Set C_a(u,v)=[z^u w^v](1+z/(1-z)+w/(1-w))^a. For each M<=s start with C_N(M,M); for each part of size a subtract the sum of C_a(u,v) C_{N-a}(M-u,M-v) over 0<=u,v<=M with u+v>s. These violations are disjoint since their masses sum to 2M<=2s. Sum over M and interpolate H from s=0,...,N-1. For degree d form Q(t)=i^(-d)H(-1/2+it). Test (i) by exact Sturm counts with multiplicities; test (ii) by isolating the two real root lists, accounting for shared roots by gcd. Retain the first failure with its partition and an exact root-count or root-order certificate."
  }
}
