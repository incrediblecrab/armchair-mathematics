{
  "action": "deepen",
  "reason": "The evidence favors equality. The next open targets over the smallest field are better approached by solving for whole families of weight blocks than by testing individual cycles. A Laurent-polynomial norm equation makes that search exact for each block width.",
  "hypothesis": {
    "idea": "Over F₄, search for blocks giving Q_n=z^d P_{n−d} with d=6,8,10,12,14. These would cover half-lengths 21,23,25,27,29 respectively, since P₁₅=z¹⁵, and each block would also cover all sufficiently large n=2^s−1+d.",
    "why": "Put z=t+t⁻¹ and f*(t)=f(t⁻¹). In an eigenbasis of T(1) with conjugate columns, a width-b block product B has entries [[u,v],[v*,u*]]. After m unit weights its trace is t^m u+t^(−m)u*. The desired padding identity therefore prescribes u=t^(b−d+1)z^(d−1), leaving only vv*=det(B)+z^(2d−2). This replaces enumeration of 3^b words by factorization of one polynomial per determinant.",
    "compute": "Recover the known (b,d)=(5,4) block as a control. For each new d and each nonzero determinant, factor the norm target over F₄[t,t⁻¹], enumerate reciprocal factor allocations and degree-compatible monomial shifts, then conjugate back and test exact factorization into b matrices T(c) with c≠0. Start at b=d+1 and widen up to the target half-length. For every hit, verify the padding identity at two consecutive lengths and the target circuit by (1). A miss excludes only the tested block family, not the conjecture."
  }
}
