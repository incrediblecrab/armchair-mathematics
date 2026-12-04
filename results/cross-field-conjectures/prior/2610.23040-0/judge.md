{
  "verdict": "no hit settles it",
  "flags": [
    {"id":"10.48550/arxiv.2610.23040","kind":"same or special case","why":"This is the source of Conjecture 3.15, and its abstract reports two-agent convergence under adjacent swaps for a limited number of items while explicitly leaving unbounded item counts open."},
    {"id":"10.48550/arxiv.1705.09444","kind":"related","why":"It reports a two-agent better-response cycle in sequential allocation, but the excerpt does not say that the cycle follows round robin using only adjacent swaps of reported preferences."},
    {"id":"arXiv:2610.23686","kind":"related","why":"Its counterexample refutes a fairness guarantee for round-robin pure Nash equilibria, not the claim that adjacent-swap dynamics reach one."},
    {"id":"10.48550/arxiv.1909.06747","kind":"related","why":"It studies how to compute one agent's best response to a fixed picking sequence, not whether successive adjacent-swap responses converge."},
    {"id":"10.48550/arxiv.2608.07414","kind":"related","why":"It studies when correlated valuations incentivize truthful picking by two agents under partial information, not convergence of adjacent-swap IRR."},
    {"id":"arXiv:2608.07414","kind":"related","why":"This is the arXiv record for the same two-agent Bayesian truthfulness result, which does not establish convergence of iterated reports."},
    {"id":"arXiv:1502.04888","kind":"related","why":"It distinguishes the existence of a pure Nash equilibrium from convergence by reporting deviation cycles, but the allocation rule is probabilistic serial rather than round robin."},
    {"id":"arXiv:2407.05460","kind":"related","why":"It states that best responses converge in two-player ordinal potential games, but no supplied text establishes that adjacent-swap IRR has such a potential."},
    {"id":"arXiv:2309.10609","kind":"related","why":"Its best-response reachability result covers most generic games with a pure Nash equilibrium and does not guarantee convergence of the specified IRR dynamics."},
    {"id":"10.48550/arxiv.1211.2169","kind":"related","why":"It proves convergence results for allocation dynamics that modify flows along blocking edges, not rankings used by a round-robin picking rule."},
    {"id":"arXiv:1909.07557","kind":"related","why":"It studies whether an agent can acquire an object through trades between network neighbors, rather than through adjacent swaps within a reported ranking."},
    {"id":"arXiv:1905.04219","kind":"related","why":"Its adjacent swaps exchange objects held by neighboring agents on a path, not neighboring entries in an IRR preference report."},
    {"id":"10.48550/arxiv.2404.19402","kind":"related","why":"It bounds the time and comparison queries needed to compute a round-robin allocation from preferences, not the number or behavior of strategic revisions."},
    {"id":"arXiv:2404.19402","kind":"related","why":"This record gives computational bounds for executing round robin on given rankings rather than a convergence result for changing rankings."},
    {"id":"10.48550/arxiv.2409.06423","kind":"related","why":"It studies fairness when the order of agents changes, whereas the conjecture concerns agents changing their reported item rankings."},
    {"id":"arXiv:2409.06423","kind":"related","why":"Its negative result for round robin concerns position envy-freeness, not failure to reach a pure Nash equilibrium."},
    {"id":"arXiv:2309.08685","kind":"related","why":"It studies the parallel complexity of computing round-robin EF1 allocations, not the convergence of strategic reports."},
    {"id":"10.48550/arxiv.2602.20929","kind":"related","why":"Its round-robin-based algorithm bounds conflicts in a fair allocation, where adjacency describes pairs of goods in a graph rather than swaps in a ranking."},
    {"id":"arXiv:2602.20929","kind":"related","why":"This record gives fairness and conflict guarantees for a round-robin variant, not equilibrium convergence under adjacent swaps."},
    {"id":"10.48550/arxiv.1908.00161","kind":"related","why":"It studies welfare and fairness guarantees for constrained round-robin reviewer assignment, not strategic convergence."},
    {"id":"arXiv:1908.00161","kind":"related","why":"This record analyzes the allocation produced by constrained round robin without claiming that iterated preference reports reach equilibrium."},
    {"id":"10.48448/d14t-j836","kind":"related","why":"It optimizes the round-robin order for reviewer assignment rather than analyzing agents' adjacent swaps of reported preferences."}
  ],
  "note":"The source's guarantee for arbitrary item counts uses item-preserving swaps, and no supplied hit proves adjacent-swap convergence for every m ≥ 5 or gives a two-agent IRR counterexample for any such m."
}