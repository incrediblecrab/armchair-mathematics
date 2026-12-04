REPORT: Neither Lean target is proved. I obtained a barrier to the proposed dual: **for every fixed \(k\), even imposing the entire Boolean correlation polytope on every \(k\) cube points cannot give a bound \(K d\) on the squared singleton objective, for any absolute \(K\).** This includes all triangle and five-point cuts, all integer weights on those points, and arbitrary joint sampling of the points. The barrier also satisfies global positive semidefiniteness, diagonal one, permutation symmetry, and Fourier degree at most \(d\) in each argument. The proof below is mathematical, not Lean-checked.

**Construction.** Write \(u_x=n^{-1}\sum_i x_i\) and \(w_{xy}=n^{-1}\sum_i x_i y_i\) in sign coordinates. For odd \(d\), define two kernels
\[
\begin{aligned}
B(x,y)&=\left(\frac{1+w_{xy}}2\right)^d,\\
Q(x,y)&=T_d(u_x/2)T_d(u_y/2)\\
&\quad+\left(\frac{1+w_{xy}}2-\frac{u_xu_y}4\right)
 U_{d-1}(u_x/2)U_{d-1}(u_y/2),
\end{aligned}
\]
where \(T_d,U_{d-1}\) are the Chebyshev polynomials. Both have degree at most \(d\) in each argument, including after multilinearization. The kernel \(B\) is the probability that \(x,y\) agree on \(d\) independent uniformly sampled coordinates. It is a Boolean correlation kernel: assign independent uniform signs to the distinct observed signatures.

For \(Q\), take the unit vectors
\[
 z_x=(x/\sqrt{2n},1/\sqrt2,0),\qquad
 e=(\mathbf1/\sqrt{2n},0,1/\sqrt2).
\]
Then \(\langle z_x,e\rangle=u_x/2\), and \(Q\) is the Gram kernel of
\[
 V_x=T_d(u_x/2)e+U_{d-1}(u_x/2)\bigl(z_x-(u_x/2)e\bigr).
\]
These vectors are unit by \(T_d(t)^2+(1-t^2)U_{d-1}(t)^2=1\).

**Uniform local comparison.** The key claim is that there exists \(\epsilon_k>0\), independent of \(n,d\), such that
\[
 (1-\epsilon_k)B+\epsilon_k Q
\]
belongs to the Boolean correlation polytope on every \(k\)-tuple, whenever \(d\ge 2^{k+1}\).

Fix a tuple and an arbitrary affine inequality \(\ell(M)\ge0\) valid on all \(ss^\top\), \(s\in\{-1,1\}^k\). Write \(p_a\) for the empirical frequency of column pattern \(a\in\{-1,1\}^k\), and \(m=2^k\). For a set \(J\) of patterns, group rows that agree on all patterns in \(J\). Assign independent uniform signs to the groups, and let \(h(J)=\mathbb E\ell(ss^\top)\). Two facts control the comparison:

1. If \(J\subseteq R\), then \(h(R)\ge 2^{-k}h(J)\). Indeed, with probability at least \(2^{-k}\) the independent signs on the finer groups agree within every coarser group. Conditional on this event the coarser signs are independent uniform, and off the event the inequality value is nonnegative.
2. On sign assignments to the groups of \(J\), the inequality is a polynomial \(h(J)+\sum_{C<D}c_{CD}s_Cs_D\), with \(|c_{CD}|\le h(J)\). Multiply the polynomial by \(s_Cs_D\) and average: the result is \(c_{CD}\), whose absolute value is at most the average of the nonnegative polynomial. The same folded coefficients evaluate \(\ell\) on any unit-diagonal matrix constant on those groups and equal to one within each group.

If \(R\) is the set of patterns observed in \(d\) independent coordinate draws, then \(\ell(B)=\mathbb E h(R)\). For any \(J\), allocate a separate block of \(\lfloor d/m\rfloor\) draws to each \(a\in J\). The chance of seeing \(a\) in its block is at least \(1-\exp(-p_a\lfloor d/m\rfloor)\). By independence and \(d\ge2m\), this gives, for some \(c_k>0\),
\[
 \ell(B)\ \ge\ c_k h(J)\prod_{a\in J}\min(1,dp_a). \tag{1}
\]

To bound \(\ell(Q)\), vary the column law: put mass \(t_a\in[0,p_a]\) on each pattern and put the remaining mass on the all-plus pattern. Compute \(u,w,Q\) from this law. With \(t\) supported on \(J\), rows grouped by \(J\) are identical, so fact 2 applies. Every order-\(r\) mixed derivative of a \(Q\) entry on this box is bounded by \(C_r d^r\) for \(r\le m\). Indeed, \(u/2\in[-1/2,1/2]\); on this fixed interval the formulas
\[
 T_d(v)=\cos(d\arccos v),\qquad
 U_{d-1}(v)=\frac{\sin(d\arccos v)}{\sqrt{1-v^2}}
\]
give the derivative bounds by the chain rule. The input moments are affine in \(t\) with bounded coefficients. Thus the corresponding derivatives of the folded \(\ell(Q)\), including its order-zero value in absolute value, are bounded by \(C'_k h(J)d^r\).

Expand \(\ell(Q(p))\) into rectangular differences based at zero, one term for each \(J\). In the \(J\)-term, integrate the differences for coordinates with \(dp_a\le1\), and expand the other differences by subtraction. Each integrated coordinate costs \(dp_a\); each expanded difference costs at most a factor two. Hence the term is bounded in absolute value by
\[
 C''_k h(J)\prod_{a\in J}\min(1,dp_a).
\]
By (1), summing the \(2^m\) terms gives \(|\ell(Q)|\le A_k\ell(B)\) for a finite \(A_k\) independent of \(d,n,\ell\). Taking \(\epsilon_k=1/(1+A_k)\) proves the claim, since every affine inequality valid on the Boolean correlation polytope then holds for the mixture.

**Why the objective escapes.** Let \(H(x)=\sum_i x_i\), and let \(X,Y\) be independent uniform inputs. The objective for \(Q\) is
\[
 \mathbb E[H(X)H(Y)Q(X,Y)]
 =\|\mathbb E[H(X)V_X]\|^2
 \ge \bigl(\mathbb E[H(X)T_d(H(X)/(2n))]\bigr)^2 .
\]
For fixed odd \(d\), \(T_d(t)=\pm dt+O_d(|t|^3)\) on \([-1/2,1/2]\). Since \(\mathbb EH^2=n\) and \(\mathbb EH^4=3n^2-2n\), the quantity inside the square is \(\pm d/2+O_d(1/n)\). The objective for \(B\) is nonnegative by positive semidefiniteness. Consequently the mixture has limiting objective at least \(\epsilon_k d^2/4\) as \(n\to\infty\). Choosing \(d\) large first, then \(n\), defeats any proposed \(K d\) bound in the fixed-\(k\) relaxation.

This is **not** a counterexample to \(P\): the Boolean sign distributions realizing different \(k\)-point submatrices need not come from one distribution on whole-cube Boolean functions. It does rule out a degree-uniform dual based solely on cuts of bounded support and the stated kernel constraints. A cut proof along this line would need support growing with degree, or an additional global consistency constraint.
