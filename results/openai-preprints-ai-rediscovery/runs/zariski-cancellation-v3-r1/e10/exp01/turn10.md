```lean
namespace SplitCylinder

open MvPolynomial

private theorem cont_eval {I : Type} (p : MvPolynomial I ℂ) :
    Continuous (fun x : I → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : I → ℂ => c))
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact continuous_mul.comp (hp.prodMk (continuous_apply i))

private theorem restrict_first {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : X → Prop) (f : X × Y → Z) (hf : Continuous f) :
    Continuous (fun z : Subtype p × Y => f (z.1.val, z.2)) := by
  have h₁ : Continuous (fun z : Subtype p × Y => z.1.val) :=
    continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : Subtype p × Y → Subtype p))
  have h₂ : Continuous (fun z : Subtype p × Y => z.2) := continuous_snd
  exact hf.comp (h₁.prodMk h₂)

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
local notation "V" => (Fin (n + 1) → ℂ)
variable (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)

private noncomputable def sample (x : V) (t : ℂ) : Polynomial A →ₐ[ℂ] ℂ :=
  Polynomial.eval₂AlgHom (((aeval x).comp e.toAlgHom).comp Polynomial.CAlgHom)
    t (fun _ => Commute.all _ _)

private theorem sample_C (x : V) (t : ℂ) (a : A) :
    sample e x t (Polynomial.C a) = eval x (e (Polynomial.C a)) := by
  simp [sample, Polynomial.eval₂AlgHom_apply]

private theorem sample_X (x : V) (t : ℂ) : sample e x t Polynomial.X = t := by
  simp [sample, Polynomial.eval₂AlgHom_apply]

private noncomputable def replaceLevel (x : V) (t : ℂ) : V :=
  fun i => sample e x t (e.symm (X i))

private theorem eval_replace (x : V) (t : ℂ) (p : Polynomial A) :
    eval (replaceLevel e x t) (e p) = sample e x t p := by
  have he : aeval (replaceLevel e x t) = (sample e x t).comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  change aeval (replaceLevel e x t) (e p) = _
  rw [he, AlgHom.comp_apply]
  change sample e x t (e.symm (e p)) = _
  rw [e.symm_apply_apply]

private theorem replace_twice (x : V) (t u : ℂ) :
    replaceLevel e (replaceLevel e x t) u = replaceLevel e x u := by
  have he : sample e (replaceLevel e x t) u = sample e x u := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      change sample e (replaceLevel e x t) u (Polynomial.C a) =
        sample e x u (Polynomial.C a)
      rw [sample_C, eval_replace, sample_C, sample_C]
    · rw [sample_X, sample_X]
  funext i
  exact DFunLike.congr_fun he (e.symm (X i))

private theorem replace_original (x : V) :
    replaceLevel e x (eval x (e Polynomial.X)) = x := by
  have he : sample e x (eval x (e Polynomial.X)) = (aeval x).comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      exact sample_C e x _ a
    · exact sample_X e x _
  funext i
  change sample e x (eval x (e Polynomial.X)) (e.symm (X i)) = x i
  rw [he, AlgHom.comp_apply]
  change eval x (e (e.symm (X i))) = x i
  rw [e.apply_symm_apply, eval_X]

private theorem continuous_replace : Continuous (fun z : V × ℂ => replaceLevel e z.1 z.2) := by
  have h (p : Polynomial A) : Continuous (fun z : V × ℂ => sample e z.1 z.2 p) := by
    have step (q : Polynomial A)
        (hq : Continuous (fun z : V × ℂ => sample e z.1 z.2 q)) :
        Continuous (fun z : V × ℂ => sample e z.1 z.2 (q * Polynomial.X)) := by
      simp only [map_mul, sample_X]
      exact continuous_mul.comp (hq.prodMk continuous_snd)
    induction p using Polynomial.induction_on with
    | C a =>
      simp only [sample_C]
      exact (cont_eval _).comp continuous_fst
    | add p q hp hq =>
      simp only [map_add]
      exact continuous_add.comp (hp.prodMk hq)
    | monomial k a ih =>
      simpa only [pow_succ, ← mul_assoc] using step _ ih
  exact continuous_pi fun i => h (e.symm (X i))

private abbrev Level (c : ℂ) := {x : V // eval x (e Polynomial.X) = c}

private theorem level_replace (x : V) (t : ℂ) :
    eval (replaceLevel e x t) (e Polynomial.X) = t :=
  (eval_replace e x t Polynomial.X).trans (sample_X e x t)

private noncomputable def projectLevel (c : ℂ) (x : V) : Level e c :=
  ⟨replaceLevel e x c, level_replace e x c⟩

private theorem continuous_projectLevel (c : ℂ) : Continuous (projectLevel e c) := by
  have h : Continuous (fun x : V => (x, c)) := continuous_id.prodMk continuous_const
  exact ((continuous_replace e).comp h).subtype_mk _

set_option maxHeartbeats 2400000 in
noncomputable def fiberProductHomeomorph (c : ℂ) :
    V ≃ₜ ({x : V // eval x (e Polynomial.X) = c} × ℂ) where
  toFun x := (projectLevel e c x, eval x (e Polynomial.X))
  invFun z := replaceLevel e z.1.val z.2
  left_inv x := (replace_twice e x c _).trans (replace_original e x)
  right_inv := by
    rintro ⟨y, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change replaceLevel e (replaceLevel e y.val t) c = y.val
      calc
        _ = replaceLevel e y.val c := replace_twice e y.val t c
        _ = replaceLevel e y.val (eval y.val (e Polynomial.X)) :=
          congrArg (replaceLevel e y.val) y.property.symm
        _ = y.val := replace_original e y.val
    · exact level_replace e y.val t
  continuous_toFun := (continuous_projectLevel e c).prodMk (cont_eval (e Polynomial.X))
  continuous_invFun := restrict_first (fun x : V => eval x (e Polynomial.X) = c)
    (fun z : V × ℂ => replaceLevel e z.1 z.2) (continuous_replace e)

theorem fiberProductHomeomorph_snd (c : ℂ) (x : V) :
    (fiberProductHomeomorph e c x).2 = eval x (e Polynomial.X) := rfl

end SplitCylinder
```
