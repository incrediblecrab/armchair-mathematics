REPORT: The rank-zero covering hypothesis fails at \(N=57\). **No counterexample to the squares conjecture was found.** There is an explicit 13-index mask in which every symmetric quadruple has a positive-rank curve, so certifying more rank-zero shapes cannot close this case.

Of the 481 coprime shapes \(0<h<k\), \(h+k\le56\), full 2-descent certified 217 as rank zero. After orienting the step positively and removing constant progressions, only \((h,k)=(9,16)\) admitted a solution: the zero-start shape with square terms \(0,9,16,25\), up to square scaling. Its 39 translated and dilated windows contained 6, 7, or 8 squares (18, 13, and 8 windows, respectively). Thus all **8,302** copies of certified rank-zero shapes were safely forbidden. The benchmark has 12 squares; its 13th is \(1+24\cdot57=37^2\), just outside the window.

**Certificate that the covering strategy fails.** Even after forbidding every shape *not proved positive rank*, SAT returned the mask
\[
\{0,2,3,10,13,17,22,33,35,36,44,48,54\}.
\]
It has exactly 19 quadruples \(a<b<c<d\) with \(a+d=b+c\). Reduce each \((b-a,c-a)\) by its gcd. Below are all resulting shapes, with an integer \(X\) witnessing infinite order on \(E_{h,k}:Y^2=X(X+h^2)(X+k^2)\):
```text
(h,k;X)
(1,11;-99)    (1,33;-289)    (2,33;-726)    (3,10;-90)     (3,23;-169)
(4,17;-272)   (4,31;484)     (5,22;-450)    (6,13;-162)    (9,22;-432)
(10,41;-162)  (11,20;-396)   (11,31;-891)   (13,22;-234)   (13,35;-1183)
(14,19;-350)  (15,31;-960)   (18,19;1452)   (19,32;-400)
```
To verify each witness, take \(Y\) to be the positive integer square root of the displayed cubic. Three doublings give \(8P\ne O\), using \(X(2P)=(X^2-h^2k^2)^2/(4Y^2)\). By Mazur’s theorem, rational torsion on a curve with full rational 2-torsion has exponent at most 8. Positive rank matters here because the coset \((hk,hk(h+k))+2E_{h,k}(\mathbb Q)\) preserves the square classes of \(X,X+h^2,X+k^2\); substituting \(t=(X-hk)/(hk(h+k))\) therefore gives infinitely many rational square progressions **for each quadruple separately**.

The mask is not a progression: no common slope realizing its 13 indices was found. The computation rules out the proposed rank-zero cover, not the conjectured equality.
