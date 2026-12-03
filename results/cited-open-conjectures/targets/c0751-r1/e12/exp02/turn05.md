REPORT:

**No counterexample exists in the proposed two-mode family.** For every prime \(p\equiv15\pmod{16}\), \(p\ge79\), every such lift with at least one active mode has a direction with exactly \(m_S=(p-1)/2=N-1\) occupied planes. This holds for arbitrary real amplitudes and phases, with no bound on the frequencies beyond the one stated. It does not settle Question 1.1 for general sets.

The exact determinant computation gives a stronger obstruction than the reflection test: **at a center with nonzero coefficient vector, at most two pairs of radii can tie.** To see this, write \(H=h^2,\ J=k^2\) in \(\mathbb F_p\). For two distinct tied pairs \(\{r,t\},\{v,w\}\), let \(s,d\) be the sum and product of \(r^2,t^2\), and \(s',d'\) those of \(v^2,w^2\). The two slope-difference rows must be parallel. Substituting \(\zeta=\exp(T)\) into their zero determinant, the coefficients at degrees \(6,8,10,12\) successively force
\[
s'=s,\qquad H+J=6,\qquad HJ=1,\qquad 4(d+d')=s^2.
\]
This is exact modulo \(T^{13}\), since \(\Phi_p(X)=(X-1)^{p-1}\pmod p\). After the first equality, \(d'\ne d\) because the pairs are distinct; also \(s\ne0\) because \(-1\) is a nonsquare. Thus the first pair determines the sum **and** product of any second pair. There cannot be a third. Nor can three radii share one slope: two pairs sharing a radius would violate the first equality.

Consequently, at least \(C-4\) of the \(C=(p+1)/8\) chords at each active center have singleton slopes; outside the exceptional mode pair \(H+J=6,\ HJ=1\), at least \(C-2\) do. At most one center has zero coefficient vector. Thus \(D\ge(p-2)(C-4)\), and \(D/\binom N2\to1\) uniformly over the modes. A singleton slope gives the claimed projection count directly: a normal perpendicular to that secant and to no nonparallel secant identifies exactly its two endpoints. With no active mode the lift is planar and has \(m_S=1\).

**Exact check where the exceptional ties really occur.** Take \(p=79\), \((h,k)=(8,10)\), \(\theta=2\pi/79\), and heights
\[
z_j=A\sin(8(j-1)\theta)+B\sin(10(j-1)\theta),\quad
A=L_{10}(4)-L_{10}(8),\quad B=L_8(8)-L_8(4).
\]
The full cyclotomic census gives 772 singleton spatial directions and four double directions, accounting for all 780 chords. With \(\sigma=A L_8(1)+B L_{10}(1)\), the projection values
\[
\cos((j-1)\theta)-\sigma\sin((j-1)\theta)+z_j,\qquad j\in I,
\]
have **exactly 39 distinct levels**. Indices \(0,2\) agree by construction. Reduction modulo \(10000453\), with \(\zeta\mapsto949644\) and \(\mathrm i\mapsto3830028\), gives 39 distinct residues and no other collision. Thus even a lift tuned to realize simultaneous ties has an explicit odd plane direction.
