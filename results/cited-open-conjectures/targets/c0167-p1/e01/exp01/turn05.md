REPORT:

**No six-clique path is a counterexample.** The exact search found positive gaps for all 368,368 tuples on at most 31 vertices, up to reversal. An interlacing certificate extends this to **all** positive integer clique sizes, without assuming equal end totals. The hypothesis is therefore ruled out; the conjecture for other graphs remains unresolved.

Choose one vertex from each clique to obtain an induced \(P_6\). Its characteristic polynomial is \(f(x^2)\), where
\[
f(s)=s^3-5s^2+6s-1.
\]
Its roots \(r^2,q^2,p^2\) lie respectively in \((0,1),(1,2),(3,4)\), by endpoint signs, and sum to \(5\). Interlacing gives \(\lambda_3\ge r\), \(\lambda_{n-1}\le-q\), and \(\lambda_n\le-p\). None of these three eigenvalues is \(-1\). Vectors summing to zero within each clique supply another \(n-6\) eigenvalues equal to \(-1\). Consequently,
\[
2m=\sum_i\lambda_i^2
\;\ge\;\lambda_1^2+\lambda_2^2+(r^2+q^2+p^2)+(n-6)
=\lambda_1^2+\lambda_2^2+n-1.
\]

To finish, let \(P,N\) be the positive and negative supports of a \(\lambda_2\)-eigenvector; both are nonempty by Perron orthogonality. Summing its \(A+I\) eigenvector equation over \(P\) gives \(\lambda_2+1\le |P|\), and likewise \(\lambda_2+1\le |N|\). If there is a zero coordinate, then \(|P|+|N|<n\); otherwise connectivity gives an edge between the supports, making both inequalities strict. Thus \(2(\lambda_2+1)<n\), so
\[
2m>\lambda_1^2+(\lambda_2+1)^2\ge 2\lambda_1(\lambda_2+1).
\]
The paper’s bound \(\lambda_1R\ge m\) now gives **\(R>\lambda_2+1\)**.

The near-equality trend is real even with both asymmetries. For \(t\ge2\), set \(k=t^3\) and take sizes \((k-t,t,1,2,t-1,k-t+1)\). The two end \(K_k\)’s give \(\lambda_2+1\ge k\) by interlacing and contribute at most \(k\) to \(R\). The three edges within the middle pair contribute at most \(3/t\); the \(t+2(t-1)\) edges joining it to the ends contribute less than \(3/t\), since their endpoint degrees are at least \(t\) and \(t^3\). Hence the gap satisfies **\(0<R-(\lambda_2+1)<6/t\)**: it approaches zero from above.
