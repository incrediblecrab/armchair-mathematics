```lean
namespace SplitFiber

open MvPolynomial

private theorem eval_cont {I : Type} (p : MvPolynomial I ℂ) :
    Continuous (fun x : I → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using (continuous_const : Continuous (fun _ : I → ℂ => c))
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact continuous_mul.comp (hp.prodMk (continuous_apply i))

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

theorem slice_fiber_retraction
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ) (c : ℂ) :
    ∃ r : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ), Continuous r ∧
      (∀ x, eval (r x) (e Polynomial.X) = c) ∧
      ∀ x, eval x (e Polynomial.X) = c → r x = x := by
  let ec : Polynomial A →ₐ[ℂ] A :=
    Polynomial.eval₂AlgHom (AlgHom.id ℂ A) (algebraMap ℂ A c) (fun _ => Commute.all _ _)
  have ecC (a : A) : ec (Polynomial.C a) = a := by
    simp [ec, Polynomial.eval₂AlgHom_apply]
  have ecX : ec Polynomial.X = algebraMap ℂ A c := by
    simp [ec, Polynomial.eval₂AlgHom_apply]
  let K : Polynomial A →ₐ[ℂ] Polynomial A := Polynomial.CAlgHom.comp ec
  have hKX : K Polynomial.X = algebraMap ℂ (Polynomial A) c := by
    change Polynomial.C (ec Polynomial.X) = _
    rw [ecX, Polynomial.algebraMap_apply]
  let F := (e.toAlgHom.comp K).comp e.symm.toAlgHom
  have hFs : F (e Polynomial.X) = C c := by
    change e (K (e.symm (e Polynomial.X))) = _
    rw [e.symm_apply_apply, hKX, e.commutes]
    rfl
  let r (x : Fin (n+1) → ℂ) (i : Fin (n+1)) := eval x (F (X i))
  have hr (x : Fin (n+1) → ℂ) : aeval (r x) = (aeval x).comp F := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X] <;> rfl
  have hrp (x : Fin (n+1) → ℂ) (p : MvPolynomial (Fin (n+1)) ℂ) :
      eval (r x) p = eval x (F p) := DFunLike.congr_fun (hr x) p
  refine ⟨r, continuous_pi fun i => eval_cont (F (X i)), fun x => ?_, fun x hx => ?_⟩
  · rw [hrp, hFs, eval_C]
  · let Q := (aeval x).comp e.toAlgHom
    have heq : Q.comp K = Q := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro a
        change Q (Polynomial.C (ec (Polynomial.C a))) = Q (Polynomial.C a)
        rw [ecC]
      · change Q (K Polynomial.X) = Q Polynomial.X
        rw [hKX, Q.commutes]
        exact hx.symm
    funext i
    calc
      r x i = Q (K (e.symm (X i))) := rfl
      _ = Q (e.symm (X i)) := DFunLike.congr_fun heq _
      _ = x i := by
        change eval x (e (e.symm (X i))) = _
        rw [e.apply_symm_apply, eval_X]

theorem slice_fiber_contraction
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ) (c : ℂ) :
    let V := {x : Fin (n+1) → ℂ // eval x (e Polynomial.X) = c}
    ∃ (x₀ : V) (H : ℂ × V → V), Continuous H ∧
      (∀ x, H (0, x) = x₀) ∧ ∀ x, H (1, x) = x := by
  dsimp only
  obtain ⟨r, hr, hlevel, hfix⟩ := slice_fiber_retraction e c
  refine ⟨⟨r 0, hlevel _⟩, fun p => ⟨r (p.1 • p.2.val), hlevel _⟩, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact hr.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  · intro x
    apply Subtype.ext
    change r ((0 : ℂ) • x.val) = r 0
    rw [zero_smul]
  · intro x
    apply Subtype.ext
    change r ((1 : ℂ) • x.val) = x.val
    rw [one_smul, hfix _ x.property]

theorem genus_punctures_of_euler_one (m g r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hχ : (m : ℤ) * (2 - 2 * (g : ℤ) - (r : ℤ)) = 1) :
    m = 1 ∧ g = 0 ∧ r = 1 := by
  let k : ℤ := 2 - 2 * (g : ℤ) - (r : ℤ)
  change (m : ℤ) * k = 1 at hχ
  have hm₀ : (0 : ℤ) ≤ m := by positivity
  have hk : 1 ≤ k := by
    by_contra! h
    have hnon := mul_nonpos_of_nonneg_of_nonpos hm₀ (show k ≤ 0 by omega)
    omega
  have hle : (m : ℤ) ≤ 1 := calc
    (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
    _ ≤ (m : ℤ) * k := mul_le_mul_of_nonneg_left hk hm₀
    _ = 1 := hχ
  dsimp only [k] at hk
  omega

end SplitFiber
```
