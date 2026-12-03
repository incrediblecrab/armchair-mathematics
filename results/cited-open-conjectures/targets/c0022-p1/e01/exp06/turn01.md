REPORT:

**No folded Johnson graph is a counterexample.** For \(J(2m,m)\) modulo complementation, the score in (2) is strictly increasing through \(d=\lfloor m/2\rfloor\). Its unique maximum is \(R_d=(m-1)d/(m-d)\).

For \(m\ge3\), the vertices are pairs \(\{X,X^c\}\) of complementary \(m\)-subsets of \([2m]\); adjacency means that some representatives differ by one exchange. The \(m^2\) neighbors of a representative project to distinct vertices, so \(k=m^2\). On Johnson level \(j\), the Eberlein formula in the supplied second paper gives adjacency eigenvalue \((m-j)^2-j\) and complementation eigenvalue \((-1)^j\). Thus exactly the even levels descend. Since the adjacency eigenvalues decrease with \(j\), the quotient has \(\theta_1=(m-2)^2-2\).

For the exact cosine calculation, put \(q(t)=t(m-t)\), where \(t\) is Johnson distance before folding. Counting exchanges gives \(t^2\) neighbors one shell nearer and \((m-t)^2\) one shell farther. Hence
\[
(A-kI)q(t)
=t^2(2t-m-1)+(m-t)^2(m-2t-1)
=m^2(m-1)-(4m-2)q(t).
\]
Since \(q(t)=q(m-t)\), this identity descends to quotient distance \(i=\min(t,m-t)\), including the terminal shell. As \(\theta_1-k=-(4m-2)\), the paper’s cosine recurrence with \(u_0=1\) gives
\[
1-u_i(\theta_1)=\frac{(4m-2)i(m-i)}{m^2(m-1)}.
\]
Substitution into (2) yields the strict comparison certificate
\[
R_i=\frac{(m-1)i}{m-i},\qquad
R_{i+1}-R_i=\frac{m(m-1)}{(m-i-1)(m-i)}>0
\quad(1\le i<d).
\]

The exceptional simple quotient at \(m=2\) is \(K_3\), with only \(R_1=1\); \(m=1\) gives one vertex and is excluded. This rules out the entire family, not the possibility of a counterexample elsewhere.
