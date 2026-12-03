REPORT:
**No counterexample exists on the tested diagonal.** For every integer \(t\ge3\) and \(1\le d<t/2\), the reversed-switch family with \(p=q=r=s=h=t\) is strictly smaller than the best disjoint product. The closest case is \((t,d,n)=(9,4,71)\): its size is \(14{,}064{,}426{,}370{,}894{,}947{,}812\), versus \(18{,}174{,}059{,}051{,}189{,}121{,}152\) for the product on two active blocks of 35 points and one free point, a ratio of about \(0.774\).

For the exact comparison, write \(S(m,k)=\sum_{j=0}^k\binom mj\). Katona’s parity formula gives the best product **count** on \(8t-1\) points as
\[
B_t=2\max_{i+j=3t-1}S(t+2i,i)S(t+2j,j),\qquad i,j\ge0.
\]
Summing the proposed family over \(z\) and both values of the shared point gave **9,900 strict losses, no ties**, for \(3\le t\le200\). By \(t=200\), even the best width, \(d=99\), attained less than \(0.028B_t\).

The remaining parameters are ruled out for **every** width by one bound. When \(z\ge0\), a member needs at least \(3t\) ones on \(X\cup C\) and \(2t\) zeros on \(Y\). When \(z<0\), it needs at least \(2t\) ones on \(X\) and \(3t\) zeros on \(Y\cup C\). Ignoring agreement at the shared point therefore gives
\[
N_{t,d}\le U_t:=2S(5t,2t)S(3t,t)\le 2(3125/16)^t.
\]
The last inequality uses \(S(m,k)\le(1+x)^m/x^k\) with \(x=2/3\) and \(1/2\), respectively.

Let \(P_t\) be the product count in the formula for \(B_t\) with \(|i-j|\le1\). Exact integer comparisons gave \(10^6U_t\le117511P_t\) for \(201\le t\le511\), and \(P_t>8(3125/16)^t\) for \(512\le t\le1023\). Grouping the like factors of two products and adding one free point gives \(B_{t+u}\ge2B_tB_u\). Induction in steps of 512 thus gives \(N_{t,d}<B_t/4\) for all \(t\ge512\). This rules out the proposed diagonal construction, not a counterexample to the conjecture elsewhere.
