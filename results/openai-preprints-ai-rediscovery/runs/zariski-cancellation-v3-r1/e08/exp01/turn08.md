```lean
namespace PlaneDivisorChart

abbrev Four := Fin 4 → ℂ
abbrev Two := Fin 2 → ℂ
abbrev ThreePoly := MvPolynomial (Fin 3) ℂ
abbrev FourPoly := MvPolynomial (Fin 4) ℂ

private def tail₂ (u : Four) : Two := fun i => u i.succ.succ

private def pack (x y : ℂ) (z : Two) : Four := Fin.cons x (Fin.cons y z)

@[simp] private theorem pack_zero (x y : ℂ) (z : Two) : pack x y z 0 = x := rfl
@[simp] private theorem pack_one (x y : ℂ) (z : Two) : pack x y z 1 = y := rfl

@[simp] private theorem tail_pack (x y : ℂ) (z : Two) : tail₂ (pack x y z) = z := by
  funext i
  simp [tail₂, pack]

private theorem pack_eta (u : Four) : pack (u 0) (u 1) (tail₂ u) = u := by
  funext i
  fin_cases i <;> rfl

private theorem cont_tail : Continuous tail₂ :=
  continuous_pi fun i => continuous_apply i.succ.succ

private theorem cont_pack {T : Type} [TopologicalSpace T]
    {x y : T → ℂ} {z : T → Two} (hx : Continuous x) (hy : Continuous y)
    (hz : Continuous z) : Continuous fun t => pack (x t) (y t) (z t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact (continuous_apply (0 : Fin 2)).comp hz
  · exact (continuous_apply (1 : Fin 2)).comp hz

noncomputable def val₃ (F : ThreePoly) (x : ℂ) (z : Two) : ℂ :=
  MvPolynomial.eval (Fin.cons x z) F

private theorem cont_val₃ {T : Type} [TopologicalSpace T]
    (F : ThreePoly) {x : T → ℂ} {z : T → Two} (hx : Continuous x)
    (hz : Continuous z) : Continuous fun t => val₃ F (x t) (z t) := by
  apply (MvPolynomial.continuous_eval F).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact (continuous_apply (0 : Fin 2)).comp hz
  · exact (continuous_apply (1 : Fin 2)).comp hz

def Shape (s : FourPoly) (d : ℕ) (F : ThreePoly) : Prop :=
  ∀ u : Four, MvPolynomial.eval u s = u 0 ^ d * u 1 + val₃ F (u 0) (tail₂ u)

abbrev OpenPart (s : FourPoly) (c : ℂ) :=
  {u : Four // MvPolynomial.eval u s = c ∧ u 0 ≠ 0}

abbrev ClosedPart (s : FourPoly) (c : ℂ) :=
  {u : Four // MvPolynomial.eval u s = c ∧ u 0 = 0}

abbrev Curve (F : ThreePoly) (c : ℂ) := {z : Two // val₃ F 0 z = c}
abbrev OpenParameters := {x : ℂ // x ≠ 0} × Two

noncomputable def openChart {s : FourPoly} {d : ℕ} {F : ThreePoly}
    (h : Shape s d F) (c : ℂ) : OpenPart s c ≃ₜ OpenParameters := by
  let Y : OpenParameters → ℂ := fun w => (c - val₃ F w.1.val w.2) / w.1.val ^ d
  have hx : Continuous fun w : OpenParameters => w.1.val :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous Y :=
    (continuous_const.sub (cont_val₃ F hx continuous_snd)).div (hx.pow d)
      (fun w => pow_ne_zero d w.1.property)
  have he (w : OpenParameters) :
      MvPolynomial.eval (pack w.1.val (Y w) w.2) s = c := by
    rw [h]
    simp only [pack_zero, pack_one, tail_pack, Y]
    field_simp [pow_ne_zero d w.1.property]
    ring
  have recover (u : OpenPart s c) :
      (c - val₃ F (u.val 0) (tail₂ u.val)) / u.val 0 ^ d = u.val 1 := by
    apply (div_eq_iff (pow_ne_zero d u.property.2)).mpr
    have hu := (h u.val).symm.trans u.property.1
    linear_combination -hu
  exact {
    toFun := fun u => (⟨u.val 0, u.property.2⟩, tail₂ u.val)
    invFun := fun w => ⟨pack w.1.val (Y w) w.2, he w, w.1.property⟩
    left_inv := fun u => Subtype.ext (by
      change pack (u.val 0) ((c - val₃ F (u.val 0) (tail₂ u.val)) / u.val 0 ^ d)
        (tail₂ u.val) = u.val
      rw [recover, pack_eta])
    right_inv := fun w => Prod.ext (Subtype.ext rfl) (tail_pack w.1.val (Y w) w.2)
    continuous_toFun := (((continuous_apply (0 : Fin 4)).comp continuous_subtype_val).subtype_mk
      (fun u : OpenPart s c => u.property.2)).prodMk (cont_tail.comp continuous_subtype_val)
    continuous_invFun := (cont_pack hx hy continuous_snd).subtype_mk
      (fun w : OpenParameters => And.intro (he w) w.1.property)
  }

noncomputable def closedChart {s : FourPoly} {d : ℕ} {F : ThreePoly}
    (hd : d ≠ 0) (h : Shape s d F) (c : ℂ) : ClosedPart s c ≃ₜ ℂ × Curve F c := by
  have hc (u : ClosedPart s c) : val₃ F 0 (tail₂ u.val) = c := by
    have hu := (h u.val).symm.trans u.property.1
    simpa only [u.property.2, zero_pow hd, zero_mul, zero_add] using hu
  have he (w : ℂ × Curve F c) : MvPolynomial.eval (pack 0 w.1 w.2.val) s = c := by
    rw [h]
    simpa only [pack_zero, pack_one, tail_pack, zero_pow hd, zero_mul, zero_add]
      using w.2.property
  exact {
    toFun := fun u => (u.val 1, ⟨tail₂ u.val, hc u⟩)
    invFun := fun w => ⟨pack 0 w.1 w.2.val, he w, rfl⟩
    left_inv := fun u => Subtype.ext (by
      change pack 0 (u.val 1) (tail₂ u.val) = u.val
      exact (congrArg (fun x => pack x (u.val 1) (tail₂ u.val)) u.property.2.symm).trans
        (pack_eta u.val))
    right_inv := fun w => Prod.ext rfl (Subtype.ext (tail_pack 0 w.1 w.2.val))
    continuous_toFun := ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).prodMk
      ((cont_tail.comp continuous_subtype_val).subtype_mk hc)
    continuous_invFun := (cont_pack (x := fun _ : ℂ × Curve F c => (0 : ℂ))
      continuous_const continuous_fst (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun w : ℂ × Curve F c => And.intro (he w) (pack_zero 0 w.1 w.2.val))
  }

end PlaneDivisorChart
```
