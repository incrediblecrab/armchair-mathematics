{
  "action": "deepen",
  "reason": "Revisit the unresolved A₆ interior 24-rows in T. A monomial change puts the row variable in just two factors, and their determinant is a monomial times the existing factor 37. This gives an exact way to combine the competing allocations before testing log-concavity.",
  "hypothesis": {
    "idea": "Every 24-row on the support (13,35,57,17,37,18) in T=(02,24,04,46,06,68) is log-concave for independent powers. Test this via the shared binomial in the 35 and 57 factors, rather than by tracking the dominant 04-allocation.",
    "why": "Write T=(a,b,c,d,e,f) and set w=b, u=a/c, v=b/c, s=d/e, t=cf/e, retaining e. This is an invertible monomial change, and a 24-step increments only the w-exponent. Put J=(1+e)s+t, Y=e((1+u)s+v), X=etv, Z=(1+e)v+(1+u)J. Up to Laurent monomials, the 35,57,37 factors are w+Y, Jw+X, Z. The key identity is D=YJ−X=esZ: resolving the difference introduces another copy of 37, not a new polynomial.",
    "compute": "For powers m,n on 35,57, let P_i=[w^i](w+Y)^m(Jw+X)^n. For i≥m, expand J(w+Y)=(Jw+X)+D to get P_i=J^(i−m) Σ_r C(m,r)C(m+n−r,i)D^r X^(m+n−r−i). For i≤m, use Y(Jw+X)=X(w+Y)+Dw to get P_i=Y^(m−i) Σ_r C(n,r)C(m+n−r,i−r)D^r X^(n−r). Sum only feasible r. Multiply by H, the prescribed powers of the remaining factors 13,17,37,18, represented respectively by 1+u+v, (1+e)(1+v)+uJ, Z, 1+v+u(s+t). The exact row is [u^α v^β s^γ t^δ e^ε]H P_i with all five loads fixed. Cross-check against Ptolemy, then test midpoint pairing in r on each side and the crossover triple at i=m separately, prioritizing interior loads with both m,n large. Failure of a summand bound is not a counterexample: compare the full three coefficients and translate any strict reversal back to T."
  }
}
