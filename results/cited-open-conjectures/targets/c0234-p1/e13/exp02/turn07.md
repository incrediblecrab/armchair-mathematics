REPORT:

**No counterexample.** The two-node construction certifies \(g(D(41,q))=g(D(42,q))=46\) for every prime power \(q\) of characteristic \(p\ge7\). In particular, \((42,7)\) is ruled out as a counterexample. The general conjecture remains open.

**Certificate over \(\mathbb F_7\).** Use the half-word
\[
w=(1,1,2,6,6,5,4,1,5,5,5,5,2,2,4,4,2,2,3,6,6,1,4).
\]
Append \(T_4(w)\), where \(T_h(w)_j=w_j/h\) for odd \(j\) and \(h w_j\) for even \(j\), indexed from 1. Starting at the zero edge, use the 46 letters alternately to increment \(l_0,r_0\), left first. After each increment, hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\).

At **both** \(k=41,42\), the replay had zero incidence residuals, returned both endpoints to zero, and visited **23 distinct vertices per part**. Every increment was nonzero, including across the cyclic join. This is a 46-cycle; the paper’s lower bound proves minimality.

**Rational lift and prime coverage.** With \(Y=X^2\), the modular half-product satisfied \(B+4C=4X^{23}\) exactly. The branch derivatives at \(Y=1,3\) were \(2,6\bmod7\), respectively. For the prescribed rational branch values \((u,v)=(2,4)\), the lift gave
\[
h=\frac{1062881}{4251480},\qquad b=\frac{11}{2125740}.
\]
All 23 peel steps had the required degrees, and the recovered letters reduced to \(w\) in order.

To reproduce the prime coverage, use the four branch pairs \((2,4),(-5,4),(2,-3),(9,11)\). For each, set
\[
h=\frac{3^{11}/u-1/(3v)}{3^{11}u-v},\qquad b=hu-1/u,\qquad A=(1-Y)^8(1-Y/3)^3.
\]
Take the unique \(\deg c<11\) with \(c(1)=u,\ c(3)=v\) and \(1+Yc(bY^{11}-hc)\equiv0\bmod A\), obtained by lifting at the two nodes and combining by CRT. Peel \((A,bY^{11}-hc)\) and append \(T_h(w)\) to the resulting half-word. All four rational words returned the zero edge under (1). For \(N_{u,v}\) the product of the absolute reduced numerators and denominators of **all 46 letters**, the exact result was
\[
\gcd N_{u,v}=2^{84}3^{67}5^{23}23^2.
\]
Outside these four primes, at least one word therefore reduces with every increment nonzero, and the polynomial incidence equations preserve closure.

**Characteristic 23** is covered separately by the half-word
\[
(3,20,20,13,14,9,7,17,1,10,1,9,17,4,21,8,2,17,6,16,4,4,8)
\]
followed by its termwise negative in forward order. Its replay again returned the zero edge with 23 distinct vertices per part at both indices. Here none of the 16 regular normalized branch pairs peeled legally, but each of the two singular pairs gave **114,194 legal peels out of \(23^4=279,841\)**. Thus a search restricted to simple branches would have missed this certificate. The remaining primes \(2,3,5\) are exceptions to the rational reduction argument, not evidence against the conjecture.
