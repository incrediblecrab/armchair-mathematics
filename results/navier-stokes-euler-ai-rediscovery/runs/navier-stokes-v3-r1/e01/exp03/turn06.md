REPORT:

**The shrinking rigid-rotation profile is excluded for every admissible force and every viscosity. Neither `Problem.answer_P` nor `Problem.answer_notP` is proved.** Two Lean results compiled without `sorry`: the rescaled momentum balance forces the derivative of the profile residual to be symmetric everywhere, whereas a profile equal to rigid rotation near the origin gives an antisymmetric difference of exactly \(2\) there.

The bridge from the velocity ansatz to the rescaled balance is mathematical, not Lean-verified here. Put \(s=T-t>0\), \(y=x/\sqrt{s}\), and \(v(x,t)=s^{-1/2}U(y)\). At fixed \(x\), \(\partial_t y=y/(2s)\); at fixed \(t\), \(D_xy=s^{-1/2}I\). Thus
\[
\partial_t v=\frac{U(y)+DU(y)y}{2s^{3/2}},\qquad
D_xv\,v=\frac{DU(y)U(y)}{s^{3/2}},\qquad
\Delta_xv=\frac{\Delta U(y)}{s^{3/2}}.
\]
Let \(R(y)=(U(y)+DU(y)y)/2+DU(y)U(y)-\nu\Delta U(y)\). Multiplying the momentum equation by \(s^{3/2}\) and setting \(q_s(x)=p(x,T-s)\) gives precisely the `hbalance` hypothesis below. The pressure slice is \(C^2\) because \(T-s>0\) and the pressure is smooth there.

For vectors \(a,b\), write \(S_{a,b}R=\langle DR\,a,b\rangle-\langle DR\,b,a\rangle\). Differentiating the balance in \(y\) supplies one more factor \(\sqrt{s}\). The pressure contribution vanishes by symmetry of \(D^2q_s\), giving
\[
S_{a,b}R(y)=s^2 S_{a,b}\bigl(f(\cdot,T-s)\bigr)(\sqrt{s}\,y).
\]
The force decay hypothesis at \(m=1,K=0\) bounds the full derivative norm by a single \(C\). Its spatial derivative in direction \(a\) is the full derivative applied to \((a,0)\), whose norm is \(\|a\|\). Consequently \(|S_{a,b}R(y)|\le 2C\|a\|\|b\|s^2\) for every \(0<s<T\). The left side is independent of \(s\), so it is zero.

This is the compiled theorem from turn 4, in `VortexScreen`, using the helpers from that block:

```lean
theorem profile_screen {f : V → ℝ → V} (hf : AdmissibleForce f)
    {T : ℝ} (hT : 0 < T) {R : V → V}
    (hbalance : ∀ s : ℝ, 0 < s → s < T → ∃ q : V → ℝ, ContDiff ℝ 2 q ∧
      R = fun z => (s * Real.sqrt s) •
        (f (Real.sqrt s • z) (T - s) - gradient q (Real.sqrt s • z))) (y a b : V) :
    inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a := by
  obtain ⟨B, hB⟩ := force_bound hf a b
  apply sub_eq_zero.mp
  apply squeeze _ B T hT
  intro s hs hsT
  obtain ⟨q, hq, hR⟩ := hbalance s hs hsT
  have heq := scaled_skew hf hq (s * Real.sqrt s) (Real.sqrt s) (T - s)
    (sub_nonneg.mpr hsT.le) hR y a b
  have hd : s * Real.sqrt s * Real.sqrt s = s ^ 2 := by
    rw [mul_assoc, ← sq, Real.sq_sqrt hs.le, sq]
  rw [heq, hd, abs_mul, abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left (hB _ _ (sub_nonneg.mpr hsT.le)) (sq_nonneg s)
```

For the concrete test, let \(A(y_1,y_2,y_3)=(-y_2,y_1,0)\). If \(U(y)=Ay\) near zero, then \(DU=A\) and \(D^2U=0\) there. Hence \(R(y)=(A+A^2)y\) near zero, regardless of \(\nu\) or how \(U\) is extended. On the first two coordinate vectors, \(A+A^2\) takes the values \(e_2-e_1\) and \(-e_1-e_2\), respectively. Thus \(S_{e_1,e_2}R(0)=1-(-1)=2\). Turn 5 verified this using the orthonormal trace of the second derivative for the Laplacian:

```lean
theorem rotating_profile_test (ν : ℝ) {U : V → V}
    (hU : U =ᶠ[𝓝 (0 : V)] ⇑spin) :
    inner ℝ (fderiv ℝ (residual ν U) 0 (axes 0)) (axes 1) -
      inner ℝ (fderiv ℝ (residual ν U) 0 (axes 1)) (axes 0) = 2 :=
  core_skew (residual_core ν hU)
```

Applying `profile_screen` at those same vectors would make that difference zero. **It is the proposed velocity that fails the momentum balance**, not the admissible data that fail to have a solution. The argument therefore rules out this counterexample strategy for every profile with nonzero residual curl even at one point. It gives no conclusion about profiles with curl-free residual or about global existence for arbitrary data.
