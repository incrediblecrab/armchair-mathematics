REPORT:

Neither `answer_P` nor `answer_notP` is proved. The line establishes a superlinear benchmark: over every field \(K\), for \(n=2^k\) with \(k\ge1\), every `Computes` circuit of size \(s\) for \(f_n=\sum_{i<n}y_i x_i^n\) satisfies \(nk\le 3s\). The target has a verifier of budget \(16n\), so \(3W_K(16n)\ge nk\). This rules out every affine bound on \(W_K\), but not a polynomial bound. In fact, the target family itself belongs to `VP K`.

**Lean status.** `LBFinite.tapeOfComputes` (turn 14), `LBFinite.powerTwoTapeBound` (turn 17), `LBVerify.targetBudget` (turn 18), and `LBCapstone.target_mem_VP` (turn 19) elaborated in separate submissions with no errors in those declarations. Every run nevertheless exited 1: the supplied prefix uses `coeff d p` in l09 where this Mathlib expects `p.coeff d`, and l11 fails downstream. There was no clean combined build or axiom audit. The final join, **not independently compiled**, is:

```lean
theorem benchmark_lower (K : Type) [Field K] (k s : ℕ)
    (hc : LBVerify.Covers K (16 * 2^k) s) : 2^k * k ≤ 3*s := by
  by_cases hk : 1 ≤ k
  · have h : Computes (LBJoined.target K (Fin (2^k)) (2^k)) s :=
      hc _ _ (LBVerify.targetBudget K k)
    obtain ⟨T⟩ := LBFinite.tapeOfComputes h
    simpa only [Fintype.card_fin] using LBFinite.powerTwoTapeBound hk T
  · simp [show k = 0 by omega]
```

**Why the bound holds.** For the actual output gate \(o<s\), set \(v_j=\ell_j|_{y=0}\) and \(w_{ji}=(\partial_{y_i}\ell_j)|_{y=0}\). The reverse sweep maintains, simultaneously for every \(i\),
\[
w_{oi}=r_i+\sum_{j<t}c_jw_{ji}.
\]
Initially \(t=s\), \(r_i=0\), and only \(c_o=1\); the output need not be last. Removing an addition gate sends its adjoint to both operands. Removing a product gate with operands \(a,b\) sends \(c_tv_b\) to \(a\) and \(c_tv_a\) to \(b\). These updates add even when \(a=b\). At a leaf, \(w_{ti}\) is zero or one, so its contribution to \(r_i\) needs no product. At \(t=0\) the outputs are \(x_i^n\). The forward and reverse sweeps therefore give one triangular tape with \(q=3s\) affine-product slots, including padding.

Over the algebraic closure, impose \(x_i^n=1\) if \(n\ne0\) in the field, and \(x_i^n=x_i\) otherwise. The first equation has \(n\) simple roots; the second has zero and the \(n-1\) distinct roots of unity of order dividing \(n-1\), with derivative of \(X^n-X\) equal to \(-1\). Thus the grid has \(n^n\) points, each with a unique triangular lift. For lifts \(p,t\), a product row \(z=LR\) satisfies
\[
\Delta z=R(t)\Delta L+L(p)\Delta R.
\]
Off the diagonal, the nonzero difference vector is in the resulting matrix’s kernel. On the diagonal, triangularity determines auxiliary tangents from input tangents, and the simple-root equations force all input tangents to vanish. The determinant is therefore nonzero exactly on the diagonal. Each product row depends on \(p\) through just the scalar \(L(p)\); determinant multilinearity gives at most \(2^q\) separated terms, one per subset of product rows. The determinant matrix on the grid consequently has rank both \(n^n\) and at most \(2^q\). Hence \(nk\le q=3s\).

The verifier maintains \(S=\sum b_ix_i\), an indicator \(A\) that no bit seen is set, and \(L\) equal to the selected \(y_i\) when exactly one bit is set and zero otherwise. On reading \(b_i\), it updates \((A,L)\) to \((A(1-b_i),\,L(1-b_i)+Ay_ib_i)\). Summing \(LS^n\) over Boolean assignments gives exactly \(f_n\). It uses \(3n\) variables, degree at most \(3n+1\), and \(12n+k+4\) gates, all within \(16n\).

**Limitation.** Direct repeated squaring computes the same target in \(1+n(k+4)\) gates, matching the lower bound up to a constant factor. The benchmark is therefore sharp in order for this target; improving its analysis cannot turn this family into a VP–VNP separation.
