I don’t know a published resolution of \(P\) from memory, and I have no Lean proof of either direction. The closest precedents I know are the level-one Fourier bound for parity decision trees, recursive composition in degree-versus-sensitivity separations, and orthogonal-array trades. One proposed search has an exact answer by hand: **the best legal single-trade gain with pins and at most one coordinate-pair factor is zero**.

**Known bounds and a seed criterion.** Reflecting input coordinates preserves degree and can make every singleton coefficient nonnegative, so \(P\) is equivalent to an \(\ell_1\) bound on Fourier level one. The baseline upper bound is \(d\): the diagonal response \(q(t)=\sum_S\widehat f(S)t^{|S|}\) is bounded by \(1\) on \([-1,1]\), so Bernstein’s polynomial inequality gives \(|q'(0)|\le d\). Odd majority gives the lower scale \(d\binom{d-1}{(d-1)/2}/2^{d-1}\sim\sqrt{2d/\pi}\). For a **balanced** seed, disjoint self-composition raises its singleton sum to the \(k\)-th power while its degree is at most \(d^k\). Thus even one balanced seed with \(L>\sqrt d\) refutes every constant \(C\).

A useful reduction is \(F(x,z)=z f(zx)\) in sign notation. It is odd, preserves all old singleton coefficients, and has new singleton coefficient \(\mathbb E f\). Only even-degree monomials acquire a factor \(z\), so there is **no degree penalty when \(d\) is odd**. In particular, a cubic with \(\sum_i|\widehat f(i)|+|\mathbb E f|>\sqrt3\) would already suffice, without tracking a biased recursion.

**Affine covers.** Blais–Tan–Wan’s level-one inequality for parity decision trees is the closest literature match: it gives an \(O(\sqrt t)\) bound for parity-query depth \(t\), not Fourier degree \(d\). The bridge to the proposed cost is
\[
c(V)\le 2\dim V.
\]
Indeed, if the zero class has size \(z\), its \(z\) coordinate vectors, together with a spanning tree of differences \(e_i+e_j\) in each nonzero class \(B\), are independent vectors in \(V\). They give rank at least \(z+\sum_B(|B|-1)\). For a fractional partition, sample a cell with probability \(w_A\Pr(A)\), then a uniform point in it. The point is uniform on the cube, and monochromaticity gives
\[
L^2=\operatorname{Cov}\!\left(f,\mathbb E[Z\mid A]\right)^2
 \le \operatorname{Var}(f)\operatorname{Var}(\mathbb E[Z\mid A])
 \le \operatorname{Var}(f)\,\mathbb E[c(V_A)].
\]
This isolates the missing theorem: a cheap fractional partition, not the variance inequality. I don’t know such a theorem in terms of \(d\), or the six-bit LP optimum.

**Two preserved biases.** Kushilevitz’s six-variable cubic and its recursive use in separating block sensitivity from degree are relevant precedents. The distinction is that sensitivity at a cube vertex is not singleton gain under a product measure. For the proposed search, a useful row check is Bessel’s inequality in the biased Fourier basis. If the gate’s \(0/1\) response is \(F\), its input probabilities are \(p_i\), and its output probability is \(a\), then
\[
\sum_i p_i(1-p_i)(\partial_iF)^2\le a(1-a).
\]
Also, the multilinear response in \(0/1\) coordinates has **integer** coefficients by Möbius inversion. Hence for this cubic menu with denominator \(16\), \(4096F\) and every \(256\,\partial_iF\) are integers; no floating-point tolerance is needed to retain rows or test a spectral witness. The supplied pentagon result excludes its common golden-bias iteration (\(\varphi^2<3\)), not heterogeneous iterations. I don’t know the maximum for that menu.

**Septic trades.** The relevant coding-theory result is the Xiao–Massey spectral characterization of correlation immunity. On 16 bits, multiplying \(f\) by full parity complements every Fourier index. Thus \(\deg f\le7\) is equivalent to the resulting sign function being balanced and correlation-immune through order \(8\): its positive support is a binary orthogonal array of strength \(8\). Legal table changes become *simple orthogonal-array trades*: the removed and added point sets have identical projections with multiplicity on every eight coordinates. This is an exact constraint, unlike a relaxation using only distance distributions.

For the single-trade claim, write \(A=\{T\ne0\}\). A pin makes \(A\) disjoint from \(-A\), so a legal nonzero move must flip majority on \(A\) and its antipode. Its gain is \(-4\Pr(A)\mathbb E[\mathrm{Maj}_7 Z\mid A]\). With pins alone, legality requires at least four majority coordinates pinned to the output sign. There are at most seven pins total, so that conditional expectation is positive. A pair touching a pin reduces to the same case. For a free pair \(u,v\), legality requires majority on \(A\) to equal \(\pm x_u\), the sign of the trade up to orientation. If \(x_v=-x_u\), the pair contributes zero to \(Z\), and the remaining sum is independent of \(x_u\). If \(x_v=x_u\), monotonicity forces majority to equal \(+x_u\), so the conditional expectation is \(2\). With no pins the lone pair factor doubles under odd projection and gives no legal nonzero integer move. The proposed tie-face dictator swap attains zero with a nontrivial move. Thus **overlapping trades or a richer dictionary are necessary for positive gain**; this does not exclude a septic seed.
