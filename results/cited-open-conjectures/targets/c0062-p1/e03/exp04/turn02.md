REPORT:

**No counterexample: the proposed family is positive for every \(R\ge7\), \(c\in\{1,2,3\}\), and \(k\ge1\).** The exact computation checked all 78 shapes with \(7\le R\le32\) through their respective cutoffs \(K_D=2n-4\). Across 5,460 specializations, all 11,012,456 coefficients between the endpoints of the reduced quotient were strictly positive. The filling sum also gives a uniform certificate for the **full** coefficient, ruling out larger \(R\) rather than extrapolating to it.

**Exact filling sum.** Put \(L=R-c\), \(n=R+L\), \(N=\binom R2+\binom L2\), \(F=[2]_t[n-4]_t!\), and \(T_m(z)=\sum_{0\le a\le b\le m-2}z^{a+b}\). Write \(C(k)\) for the conjectured \(P_{(2,2,1^{n-4})}(t)\) coefficient. The supplied \(G_B\) extraction gives
\[
C(k)=\frac{t^{kN}F}{(1-t)^2}D(t^{-k},t),
\]
where
\[
\begin{aligned}
D(z,t)={}&T_R(z)+t^2T_L(z)
 +(t[R-1]_z+z^{R-1})[L]_z\\
&-[n-2]_t([R]_z+t[L]_z)+t[n]_t[n-3]_t/[2]_t .
\end{aligned}
\]
Indeed, after removing \(q^N\) and setting \(z=q^{-1}\), the one-mark sum is \([R]_z+t[L]_z\). Two marks in the same row give \(T_R\) or \(t^2T_L\). For marks in distinct rows, summing with weight \(t\) first gives \(t[R]_z[L]_z\); the equal-column cases correct this by \((1-t)z^{R-1}[L]_z\).

**Uniform sign certificate.** Set \(Y_u=z^u-1\). The identity
\[
T_m(z)=\binom m2+(m-2)\sum_{u=1}^{m-1}Y_u+
 \sum_{\substack{1\le u<v\le m-1\\v-u\ge2}}Y_uY_v
\]
follows by writing \(z^{a+b}=(1+Y_{a-1})(1+Y_{b+1})\) for \(a\ge2\), and \(z^{a+b}=1+Y_{a+b}\) otherwise.

Let \(w_{R-1}=1\) and \(w_u=t\) for \(0\le u<R-1\). Expanding \(D(z,t)-D(1,t)\) by this identity, all quadratic terms \(Y_uY_v\) have weights \(1,t^2\), or \(w_u\). The linear terms are exactly
\[
\sum_{u=1}^{R-1}\bigl(R-2+Lw_u-[n-2]_t\bigr)Y_u
+\sum_{u=1}^{L-1}\bigl(1+(R-1)t+(L-2)t^2-t[n-2]_t\bigr)Y_u.
\]
Each parenthesis divided by \(1-t\) is coefficientwise nonnegative: its coefficients before division sum to zero and have nonnegative partial sums. This is immediate through degrees 0 and 1; by degree 2 all positive summands have been included. At \(z=t^{-k}\), also \(Y_u/(1-t)=t^{-ku}[ku]_t\). Thus every linear and quadratic contribution is nonnegative after division by \((1-t)^2\), and \(t^{kN}\) clears all negative exponents.

The remaining term \(F D(1,t)/(1-t)^2\) is the same target coefficient at \(q=1\). By the paper’s \(P_\lambda(1,t)=e_{\lambda'}\) specialization and the integral hook factor, it is the target coefficient of \((1+t)^L e_2^L e_1^c\), nonnegative by the vertical Pieri rule (6.5)–(6.6).

**Effect of the competing maxima.** Let \(U=\max(2R-4,R+L-2)\), \(m=(1,2,1)_c\), \(M=2(n-4)!\), and \(f=\deg F=1+\binom{n-4}{2}\). The two highest \(z\)-coefficients of \(D\) are \(m\) and \(2+\mathbf1_{c\le2}t\). Consequently the first interior knot has the exact full coefficient
\[
[t^{k(N-U+1)}]C(k)=mM(k+1-f/2)+2\qquad(k\ge f).
\]
The tie at \(c=2\) doubles the slope relative to \(M\), but its bounded offset does not cause a sign failure. This rules out the proposed counterexample mechanism for these shapes; it does not settle Conjecture 1.5 elsewhere.
