{
  "action": "deepen",
  "reason": "At odd half-length, fixing A first turns the closure test into a quadratic modulo A. This gives both a one-parameter construction that could settle n=11 across many fields and an unrestricted test if the construction fails at (q,n)=(7,11).",
  "hypothesis": {
    "idea": "For n=2m+1, try A=(1−Y)^m and c=C/X with c(1)=1. Set h=b+1 and B/X=bY^m−hc. The determinant condition is F=1+Yc(bY^m−hc)≡0 mod A.",
    "why": "At Y=1, c=1 gives F=0 and the derivative with respect to c is −b−2. Thus for b outside {0,−1,−2}, successive coefficients in Y−1 uniquely determine c of degree less than m. A rational b that peels into legal shears gives a witness in every characteristic except an explicitly computable finite set.",
    "compute": "Start with m=5 (k=17,18; target girth 22). Lift c, form D=F/A, peel, and replay successful words using (1). For any unresolved small field, starting with F₇, drop the repeated-root restriction: enumerate all degree-m A with A(0)=1 and all normalized g≠0, solve Yc(Y^m−c)=−1/g modulo A, and peel every monic degree-(m−1) solution. Include singular roots modulo repeated factors. Only a zero count in this unrestricted test certifies a counterexample."
  }
}
