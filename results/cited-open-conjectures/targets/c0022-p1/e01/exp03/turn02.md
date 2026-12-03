REPORT:
**No counterexample exists in this family.** The exact search tested 16,864 triples with \(1\le m\le32\), \(1\le n-2m\le32\), and \(1\le t\le m\), excluding the doubled Odd branch. Of these, 9,944 had diameter below five. All 6,920 remaining graphs failed distance-regularity already at depth two. For example, \((n,m,t)=(9,4,1)\) has diameter five, but depth-two vertices at Johnson distances one and two have respectively **7 and 4** neighbors at depth one.

The same obstruction rules out the **entire unbounded family**. Put \(q=n-m\) and \(L=\min(m,2t,n-2t)\). The positive entries of the transition row \(T_t(t,\cdot)\) occur at exactly \(j=0,\ldots,L\): the valid choices of \(a,b\) each form an integer interval, and \(j=t+a-b\). If \(L=m\), every same-sign vertex is reachable in at most two steps, so the diameter is at most three.

If \(L<m\), let \(N_j=T_t(j,t)\), the number of neighbors back at depth one from a same-sign vertex at Johnson distance \(j\). Distance-regularity requires \(N_1=N_L\), since both vertices have graph depth two. The transition formula gives
\[
N_1=\frac{n-2t}{t}\binom{m-1}{t-1}\binom{q-1}{t-1}.
\]
There are only two cases:

1. **\(2t<m\).** Here \(L=2t\) and \(N_L=\binom{2t}{t}^2\). Since \(q>m\ge2t+1\),
   \[
   N_1>\frac{2(t+1)}t\binom{2t}{t-1}^2
       =\frac{2t}{t+1}N_L\ge N_L.
   \]
2. **\(2t>q\).** Put \(r=m-t\), \(b=q-t\). Then \(0\le r<b<t\), \(L=r+b\), and \(N_L=\binom Lr^2\). Rewriting the same count gives
   \[
   N_1=\frac{L}{b}\binom{t+r-1}{r}\binom{t+b-1}{b-1}
       \ge \binom Lr\binom{2b}{b-1}.
   \]
   For \(b\ge2\), the last factor strictly exceeds \(\binom{2b-1}{b-1}\ge\binom Lr\), so again \(N_1>N_L\). If \(b=1\), then \(r=0\), precisely the excluded branch \(n=2m+1,\ t=m\).

On that excluded branch the supplied exact ratio gives \(R_i\le i\le d-1<R_d=d^2/(d+1)\) for every \(i<d\). Thus the hypothesis is dead: every graph in the proposed family either has too small a diameter, fails distance-regularity, or attains the maximum at \(d\). This does not settle the conjecture for other graphs.
