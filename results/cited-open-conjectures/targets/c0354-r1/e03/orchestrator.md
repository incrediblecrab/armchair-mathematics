{
  "action": "deepen",
  "reason": "Search for a family whose best cut changes with set size. This keeps the optimal product as a baseline but lets different pairs of ranks use different intersection certificates.",
  "hypothesis": {
    "idea": "On each rank k, choose either no sets or all k-sets meeting up to two prefix quotas |A∩[m]|≥a. Choose the cuts and quotas independently by rank. This includes the benchmark product: with its intersection block first and union block last, both conditions are prefix quotas on a fixed rank.",
    "why": "Two quotas let one rank use an early cut to certify compatibility with smaller sets and a later cut for larger sets. Optimizing whole rank layers tests that tradeoff jointly rather than rejecting a change because it loses against the unmodified product.",
    "compute": "Start at (n,p,q)=(17,2,2), where the strict target is 17,299 sets: P=2·93²=17,298. Enumerate distinct nonempty quota layers and count each exactly by a prefix-count DP. For a rank-k layer let L(j)=max(0,k+j−n,max_quota(a−max(0,m−j))); this is its simultaneously attainable minimum prefix-count path. Join layers of ranks k,l when max_j(L_k(j)+L_l(j)−j)≥max(p,k+l−n+q), and impose the same test on each layer with itself. By the shifted-family criterion this checks both constraints. Find a maximum-weight clique with at most one layer per rank, using the product as incumbent. For any strict win, output the rank quotas and exact layer counts and independently verify the expanded family. Equality excludes only this quota class; then test larger slacks and unequal p,q."
  }
}
