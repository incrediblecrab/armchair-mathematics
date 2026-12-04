REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The proposed compression theorem is proved: `Problem.fibre_compressed_threshold` and all its auxiliary lemmas compiled together in turn 19, with no `sorry` in the submitted block. No separate transitive axiom audit was performed.

Let \(T\) be positive and unital, \(F_y=\ker T(I-yy^\top)\) for unit \(y\), and \(W=\operatorname{span}\bigcup_y F_y\). There is a Euclidean isometry \(K:W\to\mathbb R^S\otimes\mathbb R^n\), depending **only on \(T\)**, such that the compression of \(T(Y)\) to \(W\) equals \(K^\top(I_S\otimes Y)K\) for every symmetric \(Y\). Moreover, whenever \(Y\succeq Q(x)\iff T(Y)\succeq V(x)^\top V(x)\), the equivalence survives restriction to \(W\), simultaneously for all \(x\).

**Why the compression exists.** Choose finitely many fibre vectors \(w_i\in F_{y_i}\) spanning \(W\), and put \(\ell_i(a)=a^\top y_i\). The positive functional \(Y\mapsto w_i^\top T(Y)w_i\) on symmetric matrices is represented under the trace pairing by a PSD matrix \(R_i\): positivity on \(aa^\top\) gives \(a^\top R_i a\ge0\). Its value on \(I-y_i y_i^\top\) is zero. Thus, in an orthonormal basis of \(y_i^\perp\), the nonnegative diagonal values of \(R_i\) sum to zero. Each such basis vector is in \(\ker R_i\). Since \(T(I)=I\), it follows that \(R_i=\|w_i\|^2y_i y_i^\top\).

Now set \(q_{ij}(a)=w_i^\top T(aa^\top)w_j\). PSD Cauchy–Schwarz gives
\[
|q_{ij}(a)|\le \|w_i\|\|w_j\|\,|\ell_i(a)\ell_j(a)|.
\]
If the two linear forms are independent, the quadratic \(q_{ij}\) vanishes on each kernel, so is divisible by both forms. If they are proportional, choose \(b\) outside their common kernel. For every \(z\) in that kernel, \(q_{ij}(z+tb)=O(t^2)\); its constant and linear coefficients therefore vanish. This gives divisibility by the square also in the coincident-fibre case. Hence \(q_{ij}=c_{ij}\ell_i\ell_j\).

Choose one \(b\) avoiding all the finitely many kernels. Then \(C=(c_{ij})\) is the congruence of the PSD matrix \((q_{ij}(b))\) by \(\operatorname{diag}(1/\ell_i(b))\), so \(c_{ij}=u_i^\top u_j\) for real vectors \(u_i\). Let \(L\) have columns \(w_i\) and \(J\) have columns \(u_i\otimes y_i\). The factorization gives
\[
L^\top T(Y)L=J^\top(I_S\otimes Y)J
\]
first for \(Y=aa^\top\), then for every symmetric \(Y\), since rank-one symmetric matrices span that space. At \(Y=I\) this gives \(\|Lz\|^2=\|Jz\|^2\). Thus \(Lz\mapsto Jz\) is a well-defined isometry on \(W\); the spanning vectors need not be an orthonormal basis.

**Why no threshold is lost.** Fix \(x\), write \(B=T(Q(x))-V(x)^\top V(x)\succeq0\), and fix a unit \(y\). At \(Y=Q(x)+I-yy^\top\), the output matrix \(A=T(I-yy^\top)+B\) is PSD. But \(A-\varepsilon I\) is not PSD for any \(\varepsilon>0\): by unitality and the original equivalence, it would imply \(I-yy^\top-\varepsilon I\succeq0\), contradicted by testing \(y\). Thus \(A\) has a nonzero kernel vector \(w\). Both summands are PSD, so \(w\in F_y\cap\ker B\). For every symmetric \(Y\),
\[
w^\top\!\left(T(Y)-V(x)^\top V(x)\right)w
=\|w\|^2\,y^\top(Y-Q(x))y.
\]
Every infeasible \(Y\) has a negative direction \(y\), hence a witness already in \(W\). The forward implication is PSD preservation under congruence. Only the witness \(w\) depends on \((x,y)\); the compression does not.

The exact compiled main declaration is below, with the proof body in turn 19. `fibrePull L A` denotes \(L^\top A L\).

```lean
open scoped Classical in
theorem fibre_compressed_threshold {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1) :
    ∃ S : Finset (m → ℝ), ∃ y : S → n → ℝ, ∃ U : Matrix S S ℝ,
      let L : Matrix m S ℝ := fun k i => i.val k
      let J := fibreTensorColumns y U
      (S : Set (m → ℝ)) ⊆ fibreUnion T ∧
      (∀ w ∈ Submodule.span ℝ (fibreUnion T), ∃ z, L.mulVec z = w) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm →
        fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y)) ∧
      (∀ z : S → ℝ, glueQ (1 : Matrix m m ℝ) (L.mulVec z) =
        glueQ (1 : Matrix (S × n) (S × n) ℝ) (J.mulVec z)) ∧
      ∀ (c : Type) [Fintype c] (Q : Matrix n n ℝ) (V : Matrix c m ℝ), Q.IsSymm →
        (∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (T Y - V.conjTranspose * V).PosSemidef)) →
        ∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) -
            (V * L).conjTranspose * (V * L)).PosSemidef)
```

**What fails.** Equality on an entire fibre is false, not merely unproved. Take \(T(Y)=Y\oplus Y\), \(Q(x)=x^2I\), and \(V(x)=x[I\;\;0]\). The output inequality is exactly \((Y-x^2I)\oplus Y\succeq0\), equivalent to \(Y\succeq x^2I\). Yet \(B=0\oplus x^2I\) does not kill the fibre vector \((0,y)\) when \(x\ne0\); it kills \((y,0)\), which suffices. The line therefore yields a necessary condition valid at every pencil size, but no hyperbolic example was shown to violate it, and it does not construct a pencil for an arbitrary hyperbolicity cone.
