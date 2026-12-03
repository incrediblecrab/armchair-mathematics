{
  "action": "deepen",
  "reason": "A three-cop guard-release strategy gives a new necessary condition at order 24: two exits from a robber component are not enough unless they can be nonadjacent. This can prune attachment configurations before the unrestricted game test and applies at larger orders too.",
  "hypothesis": {
    "idea": "Fix a resistant component H of G−N[v]. For each attachment x meeting H, put X=N(x)∩H. Some component C of H−X must satisfy the following: for every i∈X touching C, some component Q of C−N[i] has two nonadjacent exits. An exit is a vertex z∈N(v) outside N[x]∪N[i] with a neighbor in Q.",
    "why": "Keep cops at v and x. After observing C, send the third cop to i, confining the robber to some Q. Connectivity gives a neighbor j of i in C touching Q, and j is complete to Q: otherwise an edge q–q′ of Q distinguishing j gives the induced path v–x–i–j–q–q′. Every exit z either sees j or is complete to Q, since a missed q otherwise gives the induced path z–v–x–i–j–q. If the exits form a clique and one is complete to Q, the cop at v steps there and covers both Q and every exit. Otherwise every exit sees j: move from v to any exit and then to j, guarding all exits on both moves. With no exits, walk directly to j. Thus a clique of exits always loses.",
    "compute": "Test all four order-24 degree branches, including the degree-seven split core. For each x,C,i,Q, use the mask-pair tables to list pairs of exits that can meet Q, miss i, and coexist with all three edges xz, xz′, zz′ absent. Reject x if every C has an i for which no Q admits such a pair. During partial enumeration count still-possible future exits, not just installed ones. Run the exact induced-path and evasion certificates on any surviving completion."
  }
}
