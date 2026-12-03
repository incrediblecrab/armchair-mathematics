I know of **no counterexample** from the pre-paper literature. The three searches have useful classical tools behind them, but neither an uncancelled denominator in the reflection ratio nor a negative term in a branching sum is a negative coefficient of the normalized polynomial.

1. **Rectangle reflection: test divisibility before testing signs.** Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., Ch. VI) gives the finite-variable scalar product and triangular characterization needed here. In \(N\) variables, \(f(x)\mapsto (x_1\cdots x_N)^a f(x^{-1})\) preserves the constant-term scalar product and takes \(m_\lambda\) to \(m_{\lambda^c}\) in the rectangle. Thus it takes monic \(P_\lambda(q,t)\) to \(P_{\lambda^c}(q,t)\), and likewise at \(q=0\). This proves the claimed equality of **monic** connection coefficients. For the \(4\)-by-\(7\) example, the proposed ratio gives a sharp check: if the seed and reflected coefficients are polynomials, the seed must be divisible by \(\Phi_{3k+6}(t)\), since every numerator bracket has index strictly below \(3k+6\). A separate positive control is \(k=1\): the exact normalized coefficient is \(\prod_{s\in\lambda}[h(s)]_t\,K_{\lambda\mu}(t)\), with \(K_{\lambda\mu}\) computable by Lascoux–Schützenberger charge.

2. **Two exceptional rows: reduce the search to six branching coefficients.** Jing’s 1991 Hall–Littlewood vertex-operator construction supplies the ordered kernel; Macdonald’s one-variable skew branching rule and principal specialization supply its inputs. Put \(T_{a,b}=[z^aw^b]J_\lambda[E+z+w;q,t]\), with \(p_j(E)=(-1)^{j-1}/(1-t^j)\) and \(q=t^k\). For the proposed width-five family, the kernel in the question simplifies to the exact expression
   \[
   A_{\lambda,(4,3,1^m)}
   =\frac{[m]_t!}{(1-t)^7}
   \left(T_{4,3}-T_{4,4}+(1+t)T_{5,4}
   +(t-1)T_{5,2}-tT_{5,3}-tT_{5,5}\right).
   \]
   Indeed, at most five boxes go to \(z\), so only powers \(0,1\) of \(w/z\) can leave \(z^4\). Their weights are \(1,t-1\); symmetry gives \(T_{4,5}=T_{5,4}\). Each \(T_{a,b}\) needs just two horizontal strips, ending at \(J_\nu[E;q,t]=q^{n(\nu')}\). This reduction retains the tail factorial: it is the **whole displayed expression** whose coefficients test the conjecture.

3. **Low \(q\)-layers: prune by total replacement distance.** The relevant classical tools are the dual Cauchy identity, Schur skewing, and Hall–Littlewood Pieri (Macdonald, Chs. I and III). Write \(\delta(\alpha,\beta)=|\alpha\setminus\beta|\) for equal-size partitions. In the proposed Gram expansion, \(s_\rho^\perp\) removes \(|\rho|\) boxes and multiplication by \(s_{\rho'}\) adds that many. Hence an order-\(j\) Gram entry vanishes when \(\delta(\alpha,\beta)>j\). Triangular elimination preserves this bound: the order-zero Gram matrix is diagonal, orders add along a path, and \(\delta\) satisfies the triangle inequality. Thus for \(B_3,B_4\) one may discard **every** intermediate \(\alpha\) with \(\delta(\lambda,\alpha)+\delta(\alpha,\mu)>4\). This also justifies the claimed vanishing below \(q^3\), independently of sign assumptions.

For an **independent certificate** of any candidate, the Haglund–Haiman–Loehr filling formula (2005) gives a route using neither the reflection nor the Pieri recursion. In the ordinary Hall scalar product the exact check is
\[
[t^d]A_{\lambda\mu}(k)
=[t^d]\frac{t^{n(\lambda)}}{(1-t)^{|\lambda|}}
\left\langle\widetilde H_\lambda[X;t^k,t^{-1}],\,Q_\mu[X;t]\right\rangle .
\]
Here \(Q_\mu\), **not** \(Q'_\mu\), is intentional: extracting the original coefficient pairs \(J_\lambda\) with \(Q'_\mu\), and moving the plethystic substitution \(X\mapsto(1-t)X\) from the modified Macdonald function to the other argument turns \(Q'_\mu\) into \(Q_\mu\). I have no evaluated negative instance of this check.
