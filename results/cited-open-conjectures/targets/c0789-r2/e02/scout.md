**I know of no pre-paper construction giving a certified counterexample for \(s>3\).** Two of the proposed searches can be narrowed without enumeration: a signed first-moment test rules out the entire \(s=24\) family, and a translation-agreement test rules out every \(P(x)=x^5\) seed at \(s=37\). Neither exclusion proves Payne’s conjecture.

**\(s=24\): relative difference sets.** The classical framework is that of Elliott and Butson: the target is a relative difference set with parameters \((301,2,25,1)\). Useful small controls are \(\{0,1,3\}\subset C_8\) and \(\{0,1,4,6\}\subset C_{14}\): their ordered differences cover every residue except zero and the involution exactly once, giving \(s=2,3\). At \(s=4\), the signed antipodal quotient would satisfy \(WW^\mathsf T=5I_{11}\), impossible because \(5^{11}\) is not a square.

For the proposed seven layers, put \(w_i=\sum e\) and \(M_i=\sum ex\) over the entries \((x,i,e)\) of layer \(i\), working modulo 43. Here \(w_0=5\) and all other \(w_i=0\). Every nonzero difference layer \(r\) must contain each coordinate with both signs, so its signed first moment must vanish. The stated group law gives that moment exactly:
\[
0=\sum_i\bigl(w_iM_{i+r}-4^r w_{i+r}M_i\bigr)
  =5(M_r-4^rM_{-r}).
\]
Thus \(M_1=4M_{-1}\) and \(M_2=16M_{-2}\). But the generation rule gives \(M_2=6M_1\) and \(M_{-2}=6M_{-1}\), forcing \(M_{-1}=M_1=0\). Since \(M_1=t-(t+d)=-d\), this forces \(d=0\), which produces the forbidden difference \((0,0,-1)\). **No choice of \(d,b,t,u\) works**, independently of the within-layer test.

**\(s=15\): Hussain chains and Kramer–Mesner orbit incidence.** *Hussain chains* are the classical biplane construction to look for: relative to a distinguished block, an outside point gives a 2-factor on that block, not necessarily a Hamilton cycle. The proposed star model is the dual description. The Kramer–Mesner method (1976) fits the prescribed \(A_6\) action: the two stabilizers have orders \(6\) and \(8\), and their edge orbits give the candidate factors. Keep the signing separate. For a surviving support, put one bit on each incidence; the four bits shared by each pair of rows must sum to one modulo two. An exact **non-signability certificate** is an odd collection of these equations in which every incidence occurs evenly. This tests all signings, not just invariant ones.

**\(s=37\): permutation arrays and translation agreements.** Put \(F(x)=T(x)-x\). Against conjugation by translation through \(c\ne0\), the required agreement count is exactly the number of solutions of
\[
F(x+c)=F(x),\qquad x,x+c\ne d.
\]
There is no agreement at infinity, and these conjugates are neither the seed nor its inverse.

For \(P(x)=x^5\), before excluding \(d\), the solutions pair under \(x\mapsto-2b-c-x\). The only possible unpaired solution requires \(a(c/2)^4=1\), which holds for at most four shifts. Excluding \(d\) can change parity for at most eight more shifts: \(F(y)=F(d)\) has at most four roots other than \(d\), each affecting only \(c=\pm(y-d)\). Thus at most 12 of the 36 shifts can have odd agreement count; all 36 would need count one. For \(P(x)=(x^5+1)^5\), the same translation test is available exactly by taking \(\deg\gcd(F(X+c)-F(X),X^{37}-X)\) and removing the excluded roots. I have no exclusion or certificate for that second family or for the \(A_6\) support search.
