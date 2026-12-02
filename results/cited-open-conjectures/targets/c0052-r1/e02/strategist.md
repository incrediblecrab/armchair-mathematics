[
  {
    "idea": "Test middle rows when two large multiplicities compete: M=(r,1,s), with r in {10,16,22} and s in {r-1,r,r+1}.",
    "why": "The evidence favors the conjecture, but the large-terminal-block search kept the prefix size fixed at six. Here the two large blocks have comparable sizes, and the intervening singleton changes degree parity before the second block acts.",
    "compute": "Compute F=B_s D B_r(x) exactly using the logged substitution, caching the series powers modulo u^(s+1). For n=floor(|M|/2), extract every row P with |i-floor(n/2)|<=2. Form S=P/gcd(P,P') and count its real zeros by whole-line Sturm variations.",
    "progress_signal": "A count below deg(S) gives a counterexample: report (r,1,s), i, the integer coefficients of P, and both Sturm variations. Full counts exclude all 45 targeted rows, including both parities of row degree."
  },
  {
    "idea": "Look at the low-ee, low-oe coefficients after abrupt changes of block size: L doubleton labels, then L labels of multiplicity five, then b tripleton labels, for L in {4,8,16,32} and 1<=b<=L.",
    "why": "These coefficients count trees with few even-outdegree vertices, hence few leaves and few branching vertices. They probe a different part of a high-degree row than the high-ee truncation in the log. A failure involving several consecutive coefficients can escape ordinary Newton inequalities.",
    "compute": "For i=0,1,2 compute c_j=[t^j]P through j=8. Keep only monomials of total x,y-degree at most 21: the needed degree is 2(i+j)+1, and none of the splits x→yz, y→xz, z→xy decreases it. With d=floor(|M|/2)-i, form J(s)=sum_{j=0}^8 c_j binom(8,j)/binom(d,j) s^j. Reuse each prefix as b grows.",
    "progress_signal": "A squarefree Sturm deficit for J certifies failure for P: up to a positive scalar, J is obtained by reversing P at degree d, differentiating d-8 times, and reversing at degree 8, all of which preserve real-rootedness. Recover the full row for the smallest hit; passing this test excludes only this coefficient obstruction."
  },
  {
    "idea": "Test whether several separated choices between a doubleton and two singletons can make an actual row lose real-rootedness. Use (a,E1,b,E2,c,E3,d,E4), where (a,b,c,d) permutes (3,4,5,7) and each E is independently (2) or (1,1).",
    "why": "Splitting a pair doubles the contribution from insertions at two different base vertices but leaves the same-vertex contribution unchanged. Four switches vary that mixture repeatedly while fixing total size, unlike moving one doubleton through singleton labels.",
    "compute": "For a prefix enumerator F let V=(yz,xz,xy), U=grad(F)·((V·grad)V), and W=Vᵀ Hess(F)V/2. The two exact switch outputs are B_2 F=U+W and D²F=U+2W. Cache shared prefixes and test rows i=2 through 6 for all 384 compositions by squarefree Sturm counts.",
    "progress_signal": "Compare sibling rows with identical prefixes: a full count at one switch setting and a deficit at the other isolates the responsible refinement. A deficit at either actual setting suffices; a failure only in an interpolated mixture U+λW does not."
  }
]
