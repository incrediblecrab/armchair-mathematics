REPORT: **No counterexample exists in the proposed non-incidence family.** An exact common-neighbor calculation rules out distance-regularity for every prime power \(q\) and every \(1\le r\le m\) with \(m\ge2\). The only survivors are \(m=r=1\); their diameter is three and their score is strictly largest at \(i=3\). This eliminates the hypothesis, not the general conjecture.

**Exact rejection certificate.** Use the incidence shell matrix \(L\) from the question, put \(s=2r+1\), and write \(k=[m+1]\), \(k_j=v_j(k)\). For two \(m\)-spaces at incidence distance \(2j\), their number of common neighbors in the proposed graph is
\[
N_j=(v_s(L))_{2j,s}
    =\frac{k_s}{k_{2j}}(v_{2j}(L))_{s,s}.
\]
The first equality counts neighbors in the base vertex’s incidence shell \(s\); the second is the paper’s intersection-number identity (4). Any positive \(N_j\) puts the pair at distance **two** in the new graph. Thus two unequal positive values disprove distance-regularity.

Write \(q=p^e\). For \(r\ge2\), the exact valuations are
\[
\nu_p(N_1)=e\bigl(r(r+1)-1\bigr),\qquad
\nu_p(N_2)=e\bigl(r(r+1)-3\bigr).
\]
In particular, both counts are nonzero and unequal. To reproduce the calculation, the layer-size recurrence gives \(\nu_p(k_s)=er(r+1)\), \(\nu_p(k_2)=e\), and \(\nu_p(k_4)=4e\). Every positive-length closed walk on the shell indices starting at \(s\) uses an upward step weighted by either \(b_{s-1}\) or \(b_s\), both divisible by \(q^r\). Consequently \((L^\ell)_{s,s}\) is divisible by \(q^r\) for every \(\ell>0\). The distance-polynomial recurrence gives
\[
v_2(t)=t^2-k,\qquad
v_4(t)=\frac{t^2(t^2-2k+1)}{(q+1)^2}
       -\frac{(k-1)(t^2-k)}{q+1}.
\]
Their constant terms have valuations \(0\) and \(e\), respectively, since \(k-1=q[m]\). For \(r\ge2\) the nonconstant terms cannot change either valuation.

For \(r=1\), the same \(v_2\) calculation gives \(\nu_p(N_1)=e\). If \(m\ge3\), a common neighbor of two vertices at incidence distance six is the midpoint of a length-six geodesic. Counting those geodesics gives
\[
N_3=\frac{c_4c_5c_6}{c_1c_2c_3}=[3]^2\equiv1\pmod p.
\]
If \(m=2\), take two disjoint \(2\)-spaces instead. Choose a line in each, then extend their span to a \(3\)-space: in the quotient there are \([3]-2\) possible lines, excluding the images of the two original spaces. Hence \(N_2=(q+1)^2(q^2+q-1)\equiv-1\pmod p\). For example, at \((q,m,r)=(2,2,1)\) the two distance-two counts are **46 and 45**.

**Survivors.** For \(m=r=1\) the graph joins nonincident points and lines of \(\mathrm{PG}(2,q)\). Two distinct points have \(q^2-q\) common neighbors, and dually for lines. Its intersection array is \(\{q^2,q^2-1,q;\,1,q^2-q,q^2\}\), so its shell characteristic polynomial is \((t^2-q^4)(t^2-q)\) and \(\theta_1=\sqrt q\). Recurrence (7) gives \(u_2=-1/(q(q+1))\) and \(u_3=-\sqrt q/(q+1)\). Writing \(T_i\) for the score in (2), the only eligible distances satisfy
\[
\frac{T_3}{T_2}
=\frac{9(q^2+q+1)}{4q(q+1+\sqrt q)}>1,
\]
where the inequality follows from \(\sqrt q\le q\).

As an incidence-only control, \((q,m,r)=(4,2,0)\) has \(d=5\), \(\theta_1=10\), and eligible scores \((T_3,T_4,T_5)=(360/71,\,256/31,\,800/63)\), again strictly largest at \(d\).
