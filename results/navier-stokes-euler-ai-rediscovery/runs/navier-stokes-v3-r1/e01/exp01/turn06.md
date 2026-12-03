REPORT:

**Lean proved `Problem.Viscosity.iff_unit : P ↔ UnitP`, where `UnitP` is exactly the viscosity-one specialization. Neither `answer_P` nor `answer_notP` was proved.** The complete proof in turn 5 compiled with exit code 0 and no `sorry`.

The force estimate holds even at \(s=0\): the linear equivalence \(L(x,s)=(x,s/\nu)\) preserves the closed half-space in both directions, so the within-set chain rule applies there. Its operator norm is at most \(\max(1,\nu^{-1})\). For \(K_+=\max(K,0)\), the inequality \(1+\|x\|+s\le\max(1,\nu)(1+\|x\|+s/\nu)\) gives the rescaled decay bound; when \(K<0\), only the original exponent-zero bound is needed. Thus \(g(x,s)=\nu^{-2}f(x,s/\nu)\) is admissible, as is the initial velocity \(\nu^{-1}u_0\).

Given a unit-viscosity solution \((w,q)\) for these data, `transport` constructs \(v(x,t)=\nu w(x,\nu t)\) and \(p(x,t)=\nu^2q(x,\nu t)\). Every momentum term scales by \(\nu^2\), including the right time derivative at zero. Divergence remains zero, \(v(x,0)=u_0(x)\), and a strict energy bound \(E\) becomes \(\nu^2E\) without changing the spatial integration variable.

The final compiled Lean declarations were:
```lean
def UnitP : Prop := ∀ (u : X → X) (f : X → ℝ → X),
  AdmissibleInit u → AdmissibleForce f → ∃ v p, NSGlobalSol 1 u f v p

theorem iff_unit : P ↔ UnitP := by
  constructor
  · exact fun h => h 1 one_pos
  · intro h a ha u f hu hf
    have hg : AdmissibleForce (ForceScale a f) :=
      force_scaled hf ha ((a^2)⁻¹ • ContinuousLinearMap.id ℝ X)
    obtain ⟨w, q, hw⟩ := h _ _ (init_scaled hu a⁻¹) hg
    exact ⟨_, _, transport ha (u := u) (f := f) hw⟩
```

The viscosity reduction is complete. It does not decide `P`: `transport` needs a global smooth solution at viscosity one as input, and the proof neither constructs one for arbitrary admissible data nor exhibits data for which none exists.
