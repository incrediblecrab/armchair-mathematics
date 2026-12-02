REPORT:

**No counterexample.** The forced factor \(B=(s-1)^5\) produced a 22-cycle at \(k=18\) for every prime power \(q\ge4\) except \(7,8,9\). The paper’s lower bound then gives \(g(D(18,q))=22\), and projection gives the same equality at \(k=17\). The research log already supplies a separate witness at \(q=8\). Thus **only \(q=7,9\) remain unresolved at these two levels**; failure of this family does not exclude a circuit.

**Exact witness.** All 28 rational parameters tested gave 22 nonzero shear factors whose product was exactly \(M\). For \(c=1\), the lifted polynomial was
\[
D(1+x)=1+\frac43x+\frac{127}{27}x^2+\frac{1682}{243}x^3+\frac{14444}{2187}x^4.
\]
Write the increment word as \((h_1,\ldots,h_{11},h'_1,\ldots,h'_{11})\), where \(h'_i=h_i/2\) for odd \(i\) and \(h'_i=2h_i\) for even \(i\). The first half is
```text
2187/14444, -104314568/32347917, -5906889387/3591991696,
494749854848/1261472517963, 9977758420081/2692214189296,
-7324931144521/3662909571436, -1344681436816/1926169348473,
18759515787/20818370612, 322310209/57647133, -2187/17953, 1
```
Starting at the zero edge and updating left first, replay by (1) returned **both endpoints to the all-zero 19-tuple**. All \(22\cdot17=374\) cyclic incidence residuals were zero, and the 22 vertices were distinct. For a finite-field certificate, reduction modulo \(5\) gave the same checks with the word
```text
3,1,3,1,1,4,3,1,3,1,1,4,2,4,2,3,3,4,2,4,2,3
```
The exact exceptional primes for the \(c=1\) word—those dividing an increment numerator or denominator—are
\[
2,3,7,13,17,23,43,79,157,613,1381,2113,17053,34259,62171,3158759.
\]
The word for \(c=3\) covers every prime on this list except \(2,3,7\).

**Why the field coverage is exhaustive.** Put \(t=c\), \(J=\left(\begin{smallmatrix}0&1\\H&0\end{smallmatrix}\right)\), and \(P=-(M-I)J^{-1}/z^{11}\). Then \(M=P(JPJ^{-1})\), so only the first half needs peeling. Its first column is \((-B,-zD)^T\): ten successive one-degree drops give ten nonzero increments, and the last factor is \(U(z)\). To reproduce the parameter test, compute the subresultant sequence in \(z\) of
\[
(z^2-1)^5,\qquad z(t+2)^7D(z^2)/t.
\]
The squarefree product \(E(t)\) of its leading coefficients and \(t(t+1)(t+2)\) has degree **71**, with all factors primitive over \(\mathbb Z\). Its nonroots are exactly the successful admissible parameters. Since \(M\equiv I\pmod{z^{11}}\), a full peel makes all word coefficients required by Theorem 3 at \(k=18\) vanish.

For \(q>71\), \(E\) cannot vanish on the whole field. For every prime power \(4\le q\le71\), the exact count \(q-\deg\gcd(E\bmod p,t^q-t)\) was zero **only at \(7,8,9\)**. Direct parameter sweeps independently confirmed all three failures.
