{
  "action": "team",
  "reason": "Start with an exhaustive small-tree search to catch an unexpected collision, alongside two structural searches that can reach larger trees. All three can use the same exact certificate.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a collision among unrestricted small trees; a collision obtained by attaching the same branch at two inequivalent vertices of one tree; and a collision obtained by reordering the leaf counts along a caterpillar spine.",
    "why": "The attachment test has a specific cancellation mechanism: joining two rooted trees by an edge subtracts exactly the colorings in which their roots have the same color. The caterpillar test preserves the degree multiset while varying branch placement.",
    "compute": "For a rooted tree R, let F_R(q^c) count weighted proper colorings with root color c. Compute F_R(t)=t times the product over child subtrees B of (S_B-F_B(t)), where S_B=sum_k [t^k]F_B(t)/(1-q^k). Then S_R is the stable specialization. Use modular evaluations with nonzero denominators only to filter candidates. For each match, verify nonisomorphism by canonical unrooted tree codes and compare exact polynomials (product_{j=1}^N(1-q^j)) S_R for the two N-vertex trees. Report edge lists and the common polynomial for any verified pair."
  }
}
