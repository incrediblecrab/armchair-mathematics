{
  "reduction": "I have no Lean proof of either answer. Write s = α(G) and k = sD/n. By the reported regularization, failure is equivalent to one fixed r admitting connected D-regular examples with D → ∞ and k/log D → 0; one may take a component minimizing s/n. The first possible r is 4, but it does not suffice to test r = 4 alone. Instead take the least failing r and put t = r−1. Then the desired bound is available for K_t-free graphs by minimality, unconditionally when t = 3.",
  "extreme_profiles": "The mathematical reductions below force two simultaneous conditions: for every fixed ε > 0, all but o(n) vertices lie in at least D^(r−2−ε) copies of K_(r−1) and have at least D^(2−ε) vertices within distance two. In particular n ≥ D^(2−o(1)). For r = 4, the tight regime has both triangle-rich neighborhoods and nearly quadratic two-step volume, not merely one or the other. The remaining scale is k = log D/f(D), where even arbitrarily slow divergence of f would disprove P, but f = O_r(log log D). None of these necessary conditions constructs a counterexample.",
  "families": [
    {
      "idea": "Thin a vertex set and delete its surviving K_t's.",
      "why": "This tests scarcity of the largest allowed clique, even if the least failing r is greater than 4.",
      "compute": "Suppose W has h vertices and at most hD^(t−1−ε) copies of K_t, with 0 < ε < 1. Sample with p = D^(−1+ε/(t−1))/4. Delete sampled vertices of sampled degree above 4pD, then one vertex per remaining K_t. The expected losses are at most ph/4 from degrees and p^t hD^(t−1−ε) ≤ ph/4 from cliques. Some K_t-free remainder has at least ph/2 vertices and maximum degree at most 4pD. The bound for t, using greedy for average degree below 3, gives s ≥ Ω_r(h log(pD)/D).",
      "progress_signal": "Consequently h = O_(r,ε)(kn/log D) = o(n). Apply this to the low clique-count vertices inside any induced subgraph: deleting vertices cannot increase their clique counts."
    },
    {
      "idea": "Extract a core where every independent set expands, then test two-step volume.",
      "why": "The common neighbors of a K_(r−2) form an independent set. Expansion converts a large clique-extension count into a lower bound on ambient volume.",
      "compute": "Put L = D/(k log D). Repeatedly delete the closed neighborhood of any nonempty independent J for which that neighborhood has size at most L|J| in the current graph. The chosen sets have independent union, so at most Ls = n/log D vertices are deleted. In the remaining core, almost every v lies in D^(r−2−o(1)) copies of K_(r−1), by thinning. There are at most D^(r−3) candidate K_(r−2) faces through v, so one face has a common-neighbor set J of size at least D^(1−o(1)). Its closed neighborhood in the core lies within distance two of v and has size greater than L|J|.",
      "progress_signal": "This rules out a polynomial deficit in two-step volume at any fixed positive fraction of vertices. For r = 4 the expanding independent set is simply the common neighborhood of one edge through v."
    },
    {
      "idea": "Measure the links actually exposed by a uniform independent set.",
      "why": "A difficult triangle-free neighborhood in isolation does not suffice: a counterexample needs difficult induced links with positive probability under the graph's own independent-set distribution.",
      "compute": "Choose uniform v and an independent uniform random independent set I. Expose I outside N[v], and let H consist of the h neighbors of v not blocked by that exposure. Write Z for its independent-set count and μ for their mean size. The conditional score (D+Zμ)/(1+Z) averages to 2D E|I|/n ≤ 2k. With probability at least 1/2, Z ≥ D/(4k)−1 and μ ≤ 8k. Entropy gives α(H) log 2 ≤ log Z ≤ μ log(eh/μ). Since H is K_(r−1)-free, the elementary Ramsey bound gives h = O_r((1+α(H))^(r−2)). Together these yield h = O_r((k log(2+k))^(r−2)) and α(H)/h ≤ exp(−Ω(log D/k)) along a failing sequence.",
      "progress_signal": "Thus k ≥ Ω_r(log D/log log D). A stronger averaged proof must exclude marked links with vanishing independence fraction on only polylogarithmically many vertices; high chromatic number of the full neighborhood alone is not the deciding quantity."
    },
    {
      "idea": "Rule out links of odd girth at least a constant times log log D.",
      "why": "This excludes a growing regime beyond locally bipartite graphs. Odd girth passes to the exposed link H.",
      "compute": "In any h-vertex graph of odd girth greater than 2a+1, radius-a balls are bipartite. In each remaining induced graph, some concentric balls satisfy |B_(i+1)| ≤ h^(1/a)|B_i| for i < a, by multiplying the growth ratios. Keep the larger color class of B_i and discard B_(i+1); iteration gives α/h ≥ 1/(2h^(1/a)). Comparing with the marked-link entropy estimate forces an odd cycle of length O_r(1+k log log D/log D) at a low-score mark. Using score cutoff 4k/η instead of 4k makes the exceptional fraction of vertices at most η, with constants depending on η.",
      "progress_signal": "For fixed b, η > 0, a family with at least ηn neighborhoods of odd girth ≥ b log log D cannot witness failure. In the first open case r = 4, a failing family must instead expose short odd wheel rims: the shortest odd cycle in such a link is induced and has length at least five."
    }
  ]
}
