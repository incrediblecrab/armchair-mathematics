{
  "action": "deepen",
  "reason": "The last search stopped at three reflected pairs. Four or more pairs give new ways to cancel both surviving moments. If the selected weights on one side fit in a short interval, polynomial elimination can test all odd sizes at once, rather than imposing another cutoff on n.",
  "hypothesis": {
    "idea": "Test odd-n profiles supported on k+B and its reflection n−k−B, where B contains 0 and w, has at least four elements, and 3≤w≤9. Leave both k and the distance from the center unbounded.",
    "why": "Write n=2(k+w+g)+1 with k,g≥0. Reflection kills centered rows 0 and 2. For i in B let t_i=2(w+g−i)+1 and A_i=∏_{h=0}^{i−1}(n−k−h)∏_{h=i+1}^{w}(k+h). Then A_i is C(n,k+i) times a positive factor independent of i. The two remaining equations are exactly P_j=Σ_{i∈B}(−1)^i A_i t_i^j=0 for j=1,3.",
    "compute": "For each B, compute Res_k(P_1,P_3) exactly. If nonzero, enumerate its nonnegative integer roots g, specialize both original polynomials, and recover all common nonnegative integer roots k. If the resultant vanishes identically, factor out the common component and analyze it separately; do not count it as excluded. For any candidate, report n and its support and independently certify deficit at least four by evaluating all four order-(n−3) forward differences exactly."
  }
}
