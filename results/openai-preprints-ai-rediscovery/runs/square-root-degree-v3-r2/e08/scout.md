I don’t know a theorem settling `P`, and I have no Lean proof of either answer. The closest result I recall is the **level-one Fourier bound in terms of decision-tree depth**: O’Donnell–Servedio for ordinary decision trees, and Blais–Tan–Wan for parity decision trees. Neither substitutes Fourier degree for tree depth. For the proposed searches, the affine-cover LP has a simpler exact objective, and the ternary search admits some exclusions before running an integer program.

**Known benchmarks.** Coordinate reflections preserve degree and can make every singleton coefficient nonnegative, so the question is equivalently about \(A(f)=\sum_i|\widehat f(\{i\})|\). For Boolean functions, the standard influence and Parseval identities give
\[
A(f)\le \operatorname{Inf}(f)
=\sum_S |S|\widehat f(S)^2\le \deg(f).
\]
The first inequality is equality for monotone functions. Odd majority on \(m\) bits has degree \(m\) and singleton sum \(m\binom{m-1}{(m-1)/2}/2^{m-1}\sim\sqrt{2m/\pi}\), so the proposed exponent cannot be improved. The bounded-real influence literature of Bačkurs–Bavarian and Filmus–Hatami–Keller–Lifshitz is relevant, but Booleanity matters: for odd \(d\), the bounded functions \(T_d((\sum_i x_i)/n)\), with \(T_d\) Chebyshev, have singleton-sum magnitude tending to \(d\) as \(n\to\infty\).

**1. Affine covers.** For the LP, let \(B\) have law \(p_B\), then draw \(X\) uniformly in \(B\). The exact-cover constraints make \(X\) uniform on the cube. Writing \(m_B=\mathbb E[L\mid B]\), total variance gives the *objective identity*
\[
\sum_B p_B(n-\operatorname{Var}_B L)=\sum_B p_Bm_B^2.
\]
Only fixed coordinates contribute to \(m_B\): it is the number fixed to \(+1\) minus the number fixed to \(-1\). Thus the LP can use a nonnegative integer cost \(m_B^2\) without computing any within-cell covariances. This replacement is valid **after averaging**, not cell by cell. Monochromaticity then gives \(\mathbb E[fL]=\operatorname{Cov}(f(B),m_B)\), yielding the proposed inequality.

The dual-word lemma also works as stated. In a nonconstant character class of size \(m\), let \(a\) be the sum of its orientation signs. The variance contribution is \(a^2\), so the deficit is \(m-a^2\le 2\lfloor m/2\rfloor\) by parity. Every even subset of that class is a dual word; their disjoint union with all fixed coordinates witnesses the bound. A useful comparison is that the deficit is also at most **twice the codimension**: each such class supplies \(m-1\) independent relations, and each fixed bit supplies one. This connects the argument directly to parity decision trees. The missing step is constructing a cheap *exact* cover from degree; a supply of small, overlapping monochromatic certificates is not enough.

**2. Ternary iteration.** Valiant’s amplification method for monotone formulas is the relevant construction precedent: follow the derivative at a stationary law under independent block composition. The key Boolean benchmark is exact: if a balanced degree-\(d\) gate has \(A(f)>\sqrt d\), its \(k\)-fold disjoint iterate has singleton mass \(A(f)^k\) and degree at most \(d^k\). Thus even a tiny strict win suffices; conversely, `P` would force constant **one** on balanced gates.

There is a cheap exact pruning bound for the proposed ternary law. Put \(Z=\sum_i S_i\); then \(Z+b\sim\mathrm{Bin}(2b,1/2)\). Stationarity gives \(\mathbb E|T|=1/2\), hence
\[
|\lambda|\le 2\mathbb E|TZ|
\le 1+2\mathbb E[(|Z|-1)_+].
\]
For \(b=3,4,5\) the binomial sums give \(3/2,\ 111/64,\ 125/64\), respectively. **For \(b=4\) this improves to \(55/32<\sqrt3\).** Indeed, oddness gives \(\lambda=4\mathbb E[Z\,\mathbf1_{\{T=1\}}]\). An atom with \(z\) zeros has mass \(2^z/256\), and \(2^z Z\) is even: when \(z=0\), \(Z\) is a sum of four signs. Thus \(32\lambda\) is integral. This rules out every four-input candidate with \(D\ge3\), including the near miss suggested by \(111/64\); the five-input bound rules out \(D\ge4\).

At the other end, normalize \(c_1=1\) and put \(r=c_2/c_1\). If \(D<\min(3,1+r)\), the odd interpolant of \(T\) can contain only linear monomials. Its values on the unit vectors force its coefficients into \(\{-1,0,1\}\), and its values on all sign vectors allow at most one nonzero coefficient. Stationarity therefore makes it a signed projection, not an amplifier. Together the bounds exclude the entire proposed \(b=3\) search for \(r=3/2,2\), and \(b=4\) for \(r=2\). These are arithmetic deductions, not reported solver results.

**3. Monotone minterms.** The relevant established tools are the **Margulis–Russo formula**, the minimal-path-set expansion in reliability theory, and **Möbius inversion on the union lattice**. For distinct nonempty minimal terms, the crosscut formula gives \(c_U=-\mu_{\mathcal L}(\varnothing,U)\) for each nonempty union \(U\). Thus one can cache the signed coefficients once. Replacing coordinate \(i\) by an AND of \(r_i\) private copies changes its union’s degree to \(\sum_{i\in U}r_i\) without changing \(c_U\). Equivalently, \(c_U\) is, up to sign, the reduced Euler characteristic of the losing simplicial complex restricted to \(U\); this is the connection to the topological evasiveness literature. It explains why cancellation must be tested on **individual unions**, not ranks.

For the three-edge path in the question, the disjoint pair and the triple give opposite coefficients on the same four-element union. This leaves \(\mu(p)=3p^2-2p^3\), degree \(3\), and \(\mu'(1/2)=3/2\). The proposed winning test has the right normalization: the balanced lift \(g(y,x)=y f(yx)\) retains the original singleton coefficients and adds \(\mathbb E f\) on \(y\), whose sign can be aligned. Each even-size monomial gains \(y\) and each odd-size one does not. Hence the stated strict inequality would indeed produce a balanced gate to which the iteration argument applies.
