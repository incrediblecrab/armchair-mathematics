{
  "action": "deepen",
  "reason": "Test slack seven for all positive p,q. The unrestricted middle-trace graph is independent of p,q, and the best product has only two competing cubic counts. An upper certificate would also settle slack six.",
  "hypothesis": {
    "idea": "For n=p+q+7 and p≤q, every clique has weight at most B=2 max{L(q+6,3), (p+3)L(q+4,2)}.",
    "why": "The two other product splits are dominated because L(t+6,3) and L(t+4,2)/(t+3) increase with t. Six times the difference between the two displayed terms inside the maximum is (q−3p)(q²+9q+22)+10q+54. Thus the first term wins for q≥3p; below that line the second is optimal except at (1,2) and (2,5).",
    "compute": "Enumerate maximal cliques of the d=7 trace graph, retaining one explicit clique per distinct weight polynomial W. Check the two exceptions directly. On q≥3p substitute (p,q)=(1+x,3+3x+y); on p≤q<3p use (1+x+y,1+3x+y+e), e∈{0,1}, x,y≥0. For e=1 separate y=0 from y≥1 so the exceptional points x=0,1 on y=0 are removed. Test B−W by exact forward differences in the bivariate binomial basis through total degree three. A negative coefficient is inconclusive: subdivide that region or find an integer point with W>B. For any strict win, return p,q and the clique, verify every type pair including self-pairs, and give the exact lifted count versus B."
  }
}
