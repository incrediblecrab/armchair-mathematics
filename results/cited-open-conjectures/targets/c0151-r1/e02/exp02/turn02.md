REPORT:

**No counterexample exists in this family.** For every \(b\ge2,\ t>3b,\ z\ge1\) and every split of the three spoke totals, the exact computation gives \(D:=s^+-4n^2/9<0\). Here \(n=3t+12z\) and \(\omega=3\): the three matching pairs form a clique, and four disjoint pairs would require eight points.

The certificate uses the base adjacency \(B\) and diagonal cell-size matrix \(W\). The blow-up has the nonzero spectrum of \(W^{1/2}BW^{1/2}\). Adding a positive semidefinite matrix cannot decrease its positive eigenvalues, so for any \(R\succeq0\),
\[
s^+\le\bigl\|W^{1/2}(B+R)W^{1/2}\bigr\|_F^2.
\]
Two explicit choices cover all parameters. Set \(c=t/2-b\) and \(h=t-3b>0\).

1. **For \(z\le c\):** Give matching pair \(i\) and its two spokes the column \(e_i\), and each cross pair the column \(-e_i\) for the matching pair it misses. With these columns forming \(L\), take \(R=L^\top(I-J/3)L\). Exact expansion gives
   \[
   D\le -22b^2/3+(80b-24t)z+12z^2.
   \]
   This quadratic is convex in \(z\). Its values at \(0\) and \(c\) are \(-22b^2/3\) and \(-b^2/3-2bh-9h^2\), so it is strictly negative throughout the interval.
2. **For \(z\ge c\):** With point–pair incidence matrix \(U\), take \(R=U^\top(I-J/7)U\). Then \(B+R=I+3J/7\), giving \(s^+\le 9n^2/49+(13/7)\sum_i w_i^2\). Every split satisfies \(\sum_i w_i^2\le C:=3t^2-12tb+28b^2+12z^2\). At \(z=c\), the slack \(n^2-8C\) is \(49b^2+174bh+33h^2>0\), and its derivative in \(z\) is \(72t+96z>0\). Hence \(s^+/n^2<163/392<4/9\).

The family does approach equality: for fixed \(b,z\), the Rayleigh quotient using value \(1\) on matching and spoke cells and \(1/2\) on cross cells gives a lower bound that matches the first certificate to leading order, so **\(D/t\to-24z\)**. As a direct spectral check, with \((t,b,z)=(3000,3,1)\) and spoke splits \((1,2),(2,4),(4,5)\), rational root isolation of \(BW\) gives 15 positive eigenvalues counted with multiplicity and \(-72061<D<-72060\). Thus the near-equality trend is from below; the unrestricted conjecture is not settled by this test.
