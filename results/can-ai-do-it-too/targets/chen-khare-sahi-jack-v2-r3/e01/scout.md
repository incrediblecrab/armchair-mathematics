I don’t know a pre-existing counterexample or a theorem that settles Conjecture 4. The most useful classical tools here are **Jack Pieri for the width-three test** and **two-row Jack formulas for the derivative test**. For the complex-evaluation test, the degree-two Muirhead difference already eliminates one grid point and bounds the search at every other point.

1. **Width three: use the dual cone in normalized Jack coordinates.** Stanley’s *Some combinatorial properties of Jack symmetric functions* (1989) and Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., 1995) give the Pieri and evaluation formulas needed. Write \(N_\eta=P_\eta/P_\eta(\mathbf1)\) at parameter \(\sigma\), and define \(T_j\) by
   \[
   \frac{e_j}{\binom nj}N_\eta=\sum_\nu T_j(\eta,\nu)N_\nu.
   \]
   Pieri restricts the sum to vertical \(j\)-strips; evaluation at \(\mathbf1\) makes each row sum to one. Thus a separating row \(f(\nu)=L(N_\nu)\) needs just two kinds of inequalities: \(f(\lambda)\ge f(\mu)\) on the degree-\(d\) width-at-most-three covers, and \((T_jf)(\eta)\ge(T_jf)(\theta)\) on the degree-\((d-j)\) width-two covers. The latter partitions form a **chain**: they are \((2^i,1^{d-j-2i})\) for the admissible consecutive \(i\). This tests the full reduced generator list in the question, not merely the cone of single differences. All entries are rational at the proposed parameters.

2. **The three-variable derivative: only three one-row products are needed for the upper partition.** Jing and Józefiak’s *A formula for two-row Macdonald functions* (1992) gives a two-row construction that specializes to Jack. Alternatively, put \(g_r=[z^r]\prod_{i=1}^3(1-x_i z)^{-\tau}\). By horizontal Pieri, \(g_k g_2\) has support only on \((k+2),(k+1,1),(k,2)\); \(g_{k+1}g_1\) and \(g_{k+2}\) let you eliminate the first two shapes. For the lower partition the determinant shift gives exactly
   \[
   N_{(k,1,1)}(x;\tau)=x_1x_2x_3\,\frac{g_{k-1}(x)}{g_{k-1}(\mathbf1)}.
   \]
   Perform the elimination **and the division by the value at \(\mathbf1\)** at \(\tau=1+h\) modulo \(h^2\). This yields the requested derivative without differentiating a general Jack basis. Ordinary Littlewood–Richardson multiplication suffices for the source columns at \(\sigma=1\).

3. **Complex evaluation: prune before Sturm root isolation.** In four variables the normalized Muirhead difference for \((2)\succ(1,1)\) is \((4p_2-p_1^2)/12\). Consequently every candidate must satisfy
   \[
   0<u\le \frac{4(a^2+b^2+2)-(a+b+2)^2}{8}.
   \]
   In particular, \(a=b=1\) is impossible: that source difference is exactly \(-2u/3\). There is also no need to test every normalized monomial separately. In degree \(4q+r\), \(0\le r<4\), the dominance-minimal normalized monomial is \(e_4^q e_r/\binom4r\), which is positive here: \(\prod_i(1+x_i z)=(1+az)(1+bz)(1+2z+(1+u)z^2)\) has positive coefficients. Nonnegativity of the cover differences then implies positivity of every monomial generator in that degree. For the Schur targets, Jacobi–Trudi works even when \(a=b\), with no repeated-variable limit needed.

The degree-two calculation excludes an evaluation, not a partition pair. None of these reductions supplies a row or evaluation negative on a target while nonnegative on its full source list, so none is a counterexample.
