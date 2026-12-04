REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The certificate-to-pencil implication is proved:** `Problem.Mom.certificate` compiled in turn 5 with no `sorry`. It handles repeated roots, zero roots, and singular moment matrices without assuming traciality. **Universal feasibility is false:** the Choi–Lam example contradicts positivity and the prescribed Newton moments alone, before the annihilation constraints are imposed. This rules out the proposed proof of `P`, not `P` itself.

**Lean result.** The complete checked source, including all helpers, is the single turn-5 block. Its main declaration has the following signature in `Problem.Mom`, for a real star algebra `A`. The compiler returned exit 0; no separate transitive axiom audit was run.

```lean
theorem certificate (p : MvPolynomial ι ℝ) (e : ι → ℝ) {d : ℕ} (hd : 0 < d)
    (roots : (ι → ℝ) → List ℝ) (hlen : ∀ x, (roots x).length = d)
    (he : MvPolynomial.eval e p ≠ 0)
    (hfac : ∀ x, linePolynomial p e x = C (MvPolynomial.eval e p) * momQ (roots x))
    (G : ι → A) (L : A →ₗ[ℝ] ℝ) (hG : ∀ i, star (G i) = G i)
    (hL : ∀ z, L (star z) = L z)
    (hpos : ∀ z ∈ W G (2*d), 0 ≤ L (star z * z))
    (hann : ∀ x j k, j+d+k ≤ 4*d → ∀ u ∈ W G j, ∀ v ∈ W G k,
      L (star u * aeval (gen G x) (momQ (roots x)) * v) = 0)
    (hnew : ∀ x j, j ≤ 2*d-1 →
      (d : ℝ) * L (gen G x ^ j) = ((roots x).map fun r => r ^ j).sum) :
    IsSpectrahedral (hyperbolicityCone p e)
```

Here `W G n` spans words of length at most `n`, `gen G x` is \(S_x=\sum_i x_iG_i\), and `momQ` multiplies the linear factors in the root list **with multiplicity**. The theorem assumes the displayed real factorization; it does not assume the cone already has a pencil.

The pencil has entries \(A_i[u,v]=L(u^*G_i v)\) on words of length \(<d\). Star invariance makes it symmetric. Its quadratic forms at \(x\) are exactly \(L(v^*S_xv)\) as \(v\) ranges over the word span. This uses neither a basis of independent words nor an inverse Gram matrix.

For the forward implication, fix such a \(v\) and put \(F(f)=L(v^*f(S_x)v)\). If all roots are nonnegative, `mom_square_mod` gives, for every \(b>0\), a polynomial \(s\) of degree \(<d\) with \(s^2-(X+b)=q_xD\). The repeated-root step is explicit: given \(s^2-(X+b)=QD\), replace \(s\) by \(s+cQ\). The new residual is \(Q(D+2cs+c^2Q)\). At the next root \(r\), take \(c=(\sqrt{r+b}-s(r))/Q(r)\) if \(Q(r)\ne0\); otherwise \(s(r)^2=r+b>0\), so take \(c=-D(r)/(2s(r))\). In both cases the second factor vanishes at \(r\), gaining the required factor \(X-r\). At the end, \(\deg D\le d\) unless \(D=0\). Thus `hann` kills \(F(q_xD)\), while `hpos` gives \(F(s^2)\ge0\). Consequently \(F(X)+bF(1)\ge0\) for every \(b>0\), hence \(F(X)\ge0\). This treats zero roots without claiming \(X\) itself is a square modulo \(q_x\).

Conversely, if \(r<0\) is a root, `mom_isolate` gives \(s\) of degree \(<d\), nonzero at \(r\) and zero at every other distinct root. The test vector \(s(S_x)\) belongs to the pencil’s word span. Since \(Xs^2\) has degree at most \(2d-1\), `hnew` gives its quadratic form exactly:
\[
L\bigl(s(S_x)^*S_xs(S_x)\bigr)
=\frac1d\sum_{\rho\in\mathrm{roots}(x)}\rho\,s(\rho)^2
=\frac{\operatorname{mult}(r)}d\,r\,s(r)^2<0.
\]

**Finite SDP and exact cubic test.** Write \(y_w=L(G_w)\), let \(w^*\) reverse a word, and let \(x^w\) be the product of its coordinate variables. The PSD constraint is \((y_{u^*v})_{|u|,|v|\le2d}\succeq0\), with \(y_{w^*}=y_w\). Write \(q_x(T)=\sum_{k=0}^d c_k(x)T^k\) and let \(N_j(x)\) be its unnormalized Newton sum, computed from the coefficients. The remaining polynomial identities become finite **linear** equations in \(y\) by equating coefficients in
\[
\sum_{k=0}^d c_k(x)\sum_{|w|=k}x^w y_{u^*wv}=0
\quad (|u|+d+|v|\le4d),\qquad
d\sum_{|w|=j}x^w y_w=N_j(x)
\quad(0\le j\le2d-1).
\]
If imposing \(S_e=1\), add \(\sum_i e_i y_{uiv}=y_{uv}\) through the truncation. No cyclic-word equations are needed. Although the Lean theorem takes a total linear functional, finite reversal-invariant word data extend to one on the free algebra by assigning zero to longer words; no positivity beyond the stated truncation is used.

For `graphCubic_det`, take \(v_1,v_2,v_3\) the coordinate vectors, \(v_4=(1,1,1)^\top\), and \(G_i=v_iv_i^\top\). An exact rational assignment for **every** required moment is \(y_\varnothing=1\) and
\[
y_{i_1\cdots i_k}=\frac13\prod_{j=1}^k v_{i_j}^{\top}v_{i_{j+1}},
\qquad i_{k+1}=i_1,\quad k>0.
\]
Indeed this is \(\operatorname{tr}(G_{i_1}\cdots G_{i_k})/3\). At \(e=(1,1,1,0)\), \(S_e=I\) and the given determinant identity gives \(q_x(T)=\det(TI-S_x)\). Cayley–Hamilton proves annihilation, the real symmetric spectral theorem gives the Newton moments, and the moment matrix is a Frobenius Gram matrix. Its rank is exactly nine: \(G_iG_4G_j=E_{ij}\) for \(i,j\le3\), so words of length three already span all \(3\times3\) matrices. This is an exact algebraic check, not a numerical SDP result or a separate Lean instantiation.

**Why the universal strategy fails.** Take
\[
h=x_1^2x_2^2+x_2^2x_3^2+x_3^2x_1^2+x_4^4-4x_1x_2x_3x_4,\qquad
a=2\sum_i x_i^2,\qquad p(t,x)=(t^2-a)^2-h.
\]
If \(B\) is the sum of the four positive monomials in \(h\), AM–GM gives \(4|x_1x_2x_3x_4|\le B\). Thus \(0\le h\le2B\le a^2\). The polynomial is homogeneous, equals \(1\) at the time direction, and its spatial roots are \(\pm\sqrt{a\pm\sqrt h}\); a time displacement only translates them. It is therefore a valid hyperbolic input.

The required spatial moments give \(L(1)=1\), \(L(S_x^2)=a\), and \(L(S_x^4)=a^2+h\). Hence for \(z(x)=S_x^2-a1\) one has \(L(z(x)^*z(x))=h(x)\). The word coefficients of \(z(x)\) are homogeneous quadratics in \(x\); factoring their constant PSD moment Gram matrix would express \(h\) as a sum of squares of quadratics.

The rational separator in the notes disproves this even for singular Gram matrices. Its block on the four square monomials has last diagonal \(4\) and Schur complement \(9I_3-3\mathbf1\mathbf1^\top\succeq0\); its three remaining blocks are \((1,2)^\top(1,2)\). It is therefore nonnegative on every quadratic square, yet takes \(h\) to \(3+4-4\cdot2=-1\). The contradiction uses no traciality and no annihilation equations. The checked theorem remains a sufficient criterion for individual inputs, but failure of its hypotheses cannot certify `answer_notP`.
