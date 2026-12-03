REPORT:

**The 15-vertex octahedral host admits no counterexample.** Even with independent lobe patterns and all central arcs optional, every strongly 3-connected spanning subdigraph with no \((3,3)\) vertex has **at least 12 individually removable arcs**. This bound is attained. Each lobe contributes at least two removable arcs.

The cyclic-pattern search covered 2,539,520 labeled assignments. Of these, 1,153,924 met the degree target, but none satisfied the necessary heavy-forest bound \(h\le r+s-1\).

For the unrestricted host, I enumerated all 105 two-vertex deletions \(S\) and all ordered partitions \(A,B\) of the remaining vertices into nonempty sides. Requiring each vertex to have at least three host neighbors on its own side or in \(S\) left 2,886 partitions. Their 1,824 distinct sets of \(A\to B\) arcs reduced to **42 inclusion-minimal sets, each containing two arcs**. For a degree-feasible digraph, strong 3-connectivity is equivalent to hitting all 42 sets. Deleting a heavy arc preserves minimum semidegree three, so that arc is critical exactly when it is the sole selected arc in one of these sets.

Exact optimization found that **at most 10 heavy arcs** can be certified by deleting two gateways of a face, and **at most 16** by unrestricted separators. Both maxima were attained in the same completion: 10 gateway-certified, six certified only by other separators, and 28 removable. No heavy arc internal to a fresh triangle was ever critical.

For the sharp minimum of 12, direct reachability checks verified an attaining 53-arc digraph on all **121** deletion sets of sizes zero, one, and two. Of its 15 heavy arcs, two had gateway witnesses, one had only a nongateway witness, and 12 had none. The separator mechanism therefore works for individual arcs but cannot make this host minimal. The general \(k=3\) question remains unresolved.
