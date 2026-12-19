{
  "action": "deepen",
  "reason": "At N=57, splitting 13 hits at the seventh forces seven hits in a span of at most 28. Each such cluster contains seven six-hit subsets; certifying the rational points for just one can settle the cluster without a slope cutoff.",
  "hypothesis": {
    "idea": "Use genus-two curves from six-hit subsets to eliminate seven-hit patterns, prioritizing curves shared by the most unresolved patterns.",
    "why": "For six hits at offsets H from index s, put T=(a+qs)/q. Then Y²=∏_{h∈H}(T+h) has a rational point: Y is the product of the six square roots divided by q³. In a normalized progression with q>0 and gcd(a,q)=1, the reduced denominator of T is exactly q.",
    "compute": "Enumerate the 376740 seven-hit patterns anchored at 0 with span at most 28. Translate each six-hit subset to start at 0 and deduplicate. Prioritize high-coverage curves with certified Jacobian rank at most one; use Chabauty and a Mordell–Weil sieve to certify rational-point lists where possible. For every listed T with denominator q>10000, count actual squares in every containing 57-term window and report any count above 12 with its indices. Leave patterns unresolved if none of their subsets has a complete certificate."
  }
}
