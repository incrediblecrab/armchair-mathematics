REPORT:

**No counterexample is possible for \(d\le 4\) or among the proposed diameter-five doubles.** For \(d\le 4\), there is no integer \(i\) with \(d/2<i\le d-2\). For the doubles, distance \(3\) is the only interior competitor, and it always loses strictly to distance \(5\).

Take any triangle-free strongly regular graph with parameters \((v,k,0,\mu)\), \(0<\mu<k\). Form its double by joining \(x^+\) to \(y^-\) exactly when \(x\sim y\). Counting neighbors in the distance layers gives the intersection array
\[
\{k,k-1,k-\mu,\mu,1;\;1,\mu,k-\mu,k-1,k\}.
\]
The layer matrix has characteristic polynomial \((x^2-k^2)f(x)f(-x)\), where \(f(x)=x^2-\mu x-(k-\mu)\). Its second-largest eigenvalue is the positive root \(t\) of \(f\), with \(1<t<k\). The exact cosine recurrence gives
\[
(u_0,\ldots,u_5)=(1,a,b,-b,-a,-1),\qquad
a=t/k,\quad b=\frac{\mu(t-1)}{k(k-1)}>0.
\]

Dividing the scores in (2) by their common positive factor \(1-a\) gives \(R_3=9/(1+b)\), \(R_4=16/(1+a)\), and \(R_5=25/2\). Thus \(R_3<9<25/2\), while
\[
R_4-R_5=\frac{7k-25t}{2(k+t)}.
\]
Distance \(4\) wins exactly when \(25t<7k\), ties distance \(5\) at equality, and loses otherwise.

As an explicit check, the base graph on the two-element subsets of \(\{0,1,2,3,4\}\), adjacent when disjoint, has a 20-vertex double. Its actual scores in (2) at distances \(3,4,5\) are respectively \(18/7,\ 16/5,\ 25/6\), so \(c_2^2=25/6\) at distance \(5\). This family confirms the endpoint prediction but does not settle it for other graphs.
