REPORT:

**The auxiliary bound holds in every characteristic:** every basepoint-free nine-dimensional \(V\subset S_3\) satisfies \(\dim S_1V\ge25\). Thus every rank-\(\le24\) chart forces \(\dim S_6V\le219<220=\dim S_9\). Combined with the six-profile reduction in the research log, this gives **\(u_9(3,4)=45=H'_6(3,4)\)**. There is no counterexample here; the general conjecture remains undecided.

Of the \(\binom{20}{9}=167{,}960\) cubic pivot sets, exactly \(39{,}940\) had quartic shadow at most 24. The minimum for a basepoint-free *monomial* space was 26. The following rank certificate handles all coefficients on the remaining charts without assuming the pivot monomials themselves are basepoint-free.

**Finite calculation.** For a \(j\)-dimensional quadratic space \(U\) in \(n\) variables, the following are lower bounds \(b_n(j)\) on \(\dim S_1U-\operatorname{ht}(U)\):

| \(j\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(b_3(j)\) | 0 | 2 | 4 | 5 | 6 | 7 | 7 |
| \(b_4(j)\) | 0 | 3 | 6 | 8 | 9 | 11 | 12 |

To reproduce the table, enumerate every \(j\)-subset \(P\) of quadratic monomials and form its variable shadow \(D\). Write \(P_h,D_h\) for the subsets using only the first \(h\) variables. For \(j>0\), minimize
\[
|D|-|D_h|+\max\bigl(|D_h|,h^2,10\,\mathbf1_{\{h=3,\ |P_h|>3\}}\bigr)-h
\]
over \(P\) and \(1\le h\le\min(n,j)\) with \(|P_h|\ge h\). Indeed, for \(h=\operatorname{ht}(U)\), a general restriction to \(h\) variables contains \(h\) regular quadrics, giving \(h^2\) independent linear products. For \(h=3\), an extra quadric kills the complete intersection’s one-dimensional cubic socle in the quotient, giving rank 10. In grevlex, the \(|D|-|D_h|\) outside pivots contribute independently in the restriction kernel.

**Why rank 24 is impossible.** Choose \(0\ne LQ\in V\): the locus of reducible cubics of this form has dimension 12 in \(\mathbb P^{19}\), so it meets \(\mathbb P(V)=\mathbb P^8\). Put \(U=(V:L)_2\), \(k=\dim U\), \(T=S/(L)\), and \(W=V\bmod L\). Since \(W\) is basepoint-free, \(1\le k\le6\). Write \(\delta=\dim(T/(W))_4\).

Take a ternary cubic complete intersection from \(W\), with quotient \(R\). By perfect pairing, \(D=\operatorname{ann}_R(\bar W)_2\) has dimension \(\delta\), and \(R_1D\) is orthogonal to \(\bar W\) in \(R_3\), so \(\dim R_1D\le7-(6-k)=1+k\). Identify \(D\) with its lift in \(T_2\). At most \(\operatorname{ht}(D)\) independent combinations of the three defining cubics can lie in \(T_1D\), since those combinations form a regular sequence. Thus \(b_3(\delta)\le1+k\).

The plane restriction of \(S_1V\) has rank \(15-\delta\); its kernel contains \(L(V+S_1U)\). Basepoint-freeness requires at least \(4-\operatorname{ht}(U)\) independent members of \(V\) modulo \(S_1U\). Consequently
\[
\dim S_1V\ge15-\delta+\max(9,4+b_4(k)).
\]
For \(k=1,\ldots,6\), the respective caps on \(\delta\) are \((1,1,2,3,4,6)\), giving rank bounds \((23,24,25,25,26,25)\).

Rank at most 24 therefore forces \(\delta\le1\) and \(\dim(V+S_1U)\le10\). For any nonzero \(Q\in U\), this means \(t=\dim\{M\in S_1:MQ\in V\}\) is 3 or 4. Choose three cubics \(F_i\in V\) regular modulo \(Q\). In \(A=S/(Q,F_1,F_2,F_3)\), the image \(E\) of \(V\) has dimension \(6-t\). Socle-degree-seven duality gives
\[
h_{A/\operatorname{ann}(E)}(3)=\dim A_1E,\qquad
h_{A/\operatorname{ann}(E)}(4)=6-t.
\]
The degree-three truncation of the defining ideal is already Artinian, so strict Macaulay growth applies. Since \(6-t\le3\), it forces \(\dim A_1E\ge7-t\).

Finally, the \(F_i\) contribute 12 independent linear products modulo \(Q\). The \(t\) linear multiples of \(Q\) in \(V\) contribute another 9 or 10 independent quartics *in* \((Q)\). The resulting bounds are \(9+12+4=25\) for \(t=3\) and \(10+12+3=25\) for \(t=4\). Both contradict rank 24. In a four-cubic complete intersection this leaves at least \(25-16=9\) independent products from any five-dimensional cubic subspace, whereas each proposed 46-point profile permits at most eight.
