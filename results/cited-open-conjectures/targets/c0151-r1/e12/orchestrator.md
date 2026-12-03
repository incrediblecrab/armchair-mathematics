{
  "action": "deepen",
  "reason": "No counterexample is known from these rounds. For clique number 5, randomly thinning a balanced Turán graph gives an inexpensive exact test that can reject a proposed trace bound before any flag enumeration.",
  "hypothesis": {
    "idea": "Test whether a degree-eight polynomial p(y)=y²(y+1)²h(y) can both majorize max(y,0)² on [−5/2,4] and certify tr p(5A/n)≤16 for every K₆-free graph. Fit the polynomial and flag certificate jointly.",
    "why": "In a balanced k-partite graph with cross edges retained independently with probability t, the limiting trace is p(5qt)+(k−1)p(−5t/k)+25q h(0)t(1−t), where q=1−1/k. The last term is the contribution of edge variance to the quadratic moment; higher normalized moments converge to those of the mean kernel. This expression must be ≤16 for every 2≤k≤5 and 0≤t≤1. At k=5, contact at t=1 forces 5h(0)≤p′(4)≤8.",
    "compute": "Impose the thinning inequalities and spectral majorization by interval SOS, with h(4)=1/25. If feasible, add eight-slot K₆-free host constraints with Gram blocks annihilating the balanced T₅ flag vectors. For a positive result, export rational factors and replay every host residual exactly. If infeasible, extract an exact obstruction to this certificate degree; that is not a graph counterexample."
  }
}
