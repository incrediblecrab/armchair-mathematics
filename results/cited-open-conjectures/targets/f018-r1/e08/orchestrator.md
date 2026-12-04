{
  "action": "deepen",
  "reason": "Target the outer 02-direction in the A₆ seed S. For the six-factor support (15,24,25,57,17,18), one exact inequality tests an unbounded family of powers. Unlike a numerical limit, a strict failure of this test gives a finite exponent explicitly.",
  "hypothesis": {
    "idea": "Write (a,b,c,x,y,z)=(03,36,06,02,35,68), u=cy/a, t=bx/c, s=az/b, and P=1+u+ut. Up to Laurent monomial factors, Ptolemy gives 24=P+b and 25=P. The normalized product for 15^A 57^D 17^E 18^F is W=((1+a)(1+u)+ut)^A (1+c+s(1+u))^D ((1+c)(1+a+t)+st)^E (1+a+t+st)^F.",
    "why": "One step in x multiplies by ct/b. For powers 24^B 25^C, let j be the normalized b-exponent at the center and r=B+C−j. The three coefficients are binom(B,j−d) K_d for d=−1,0,1, where K_d=[a^i c^(k+d) u^l s^m t^(h+d)] W P^(r+d). For positive endpoints the binomial contribution to M²/(LR) is (1+1/j)(1+1/(B−j)). At fixed r its infimum is 1+1/r, since B−j≤r and one can set C=0, B=r+j. Thus the exact obstruction is T=r K_− K_+−(r+1)K_0²>0; this test also catches a missing midpoint.",
    "compute": "Enumerate the coefficient tables of W P^(r−1), W P^r and W P^(r+1) exactly, joining positive endpoints rather than scanning only occupied centers. Prioritize unequal A,D,E,F and interior c-loads where both 57 and 17 can supply the mark. On T>0 take j=floor((r+1)K_0²/T)+1, B=r+j, C=0, undo the monomial shifts, and independently verify the Laurent triple by Ptolemy. If pursuing a proof instead, the precise target is log-concavity of K_d/(r+d)! for every load and r≥1; that would certify this outer direction for all six independent powers."
  }
}
