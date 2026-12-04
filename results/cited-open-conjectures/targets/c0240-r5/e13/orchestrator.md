{
  "action": "deepen",
  "reason": "Audit 41 and 43 together. At both primes, a strict counterexample must have smaller-side size at most seven or a shift adding at most four points. This removes the expensive five-run search. No counterexample is currently known from the search.",
  "hypothesis": {
    "idea": "Every case surviving this sharper overlap filter at 41 and 43 has a binary rank certificate.",
    "why": "Let k be the smaller-side size and suppose every nonzero shift has d(t)≥5. For k≥9, Pollard’s inequality for B−B at level k−9 gives Σ_{t≠0}(9−d(t))₊≤72 (for k=9 this is direct counting). Convexity gives 2^(−d)≤1/512+(1/32−1/512)(9−d)₊/4, hence H≤(p+269)/512≤312/512<2/3. For k=8, the overlaps 8−d(t) on opposite shift pairs lie in {0,1,2,3} and sum to 28. Their exponential sum is maximized by nine threes, one one and the rest zeros, giving H≤(p+127)/256≤170/256<2/3.",
    "compute": "For each prime, enumerate smaller sides of size ≤7 directly. For larger sizes, scale a shift with d(t)≤4 to 1 and enumerate masks with at most four cyclic runs. Deduplicate affinely, filter by exact H, and check every translate rank for each proposed basis; dualize for complements. Send only unresolved masks to exact signature search. Report a counterexample only with a verified pair-witness certificate and a strict exact count."
  }
}
