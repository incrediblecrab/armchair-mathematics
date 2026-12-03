{
  "action": "deepen",
  "reason": "The apparent bottleneck support S contains {0,14,42,56} = 14·{0,1,3,4}. This gives a four-offset obstruction independent of the unresolved five-offset pattern P. The same test can be applied to every surviving support, not just S.",
  "hypothesis": {
    "idea": "Every 13-element support in {0,…,56} that passes the known bounds contains a four-offset pattern ruled out by a rank-zero elliptic curve.",
    "why": "For S, write u = 14q/a > 0 after reversing to positive step and excluding zero. The four squares force (1+u)(1+3u)(1+4u) to be a rational square. Setting x = 3+12u gives a rational point on y² = x(x+1)(x+9) with x > 3. This curve has rank zero and its finite rational points have x in {-9,-3,-1,0,3}, so S cannot occur.",
    "compute": "Certify the seed curve’s rank and torsion, then run an exact support search. For each candidate support, test its translated quadruples {0,b,c,d} using y²=(x+bc)(x+bd)(x+cd), where a realization requires x=bcd·q/A>0 and A is the first square. If rank zero is certified and no torsion point has x>0, forbid every translate and positive dilation of that quadruple. Return either a checkable infeasibility certificate for 13 squares in 57 terms or a surviving support with its unresolved quadruples; a support alone is not a counterexample."
  }
}
