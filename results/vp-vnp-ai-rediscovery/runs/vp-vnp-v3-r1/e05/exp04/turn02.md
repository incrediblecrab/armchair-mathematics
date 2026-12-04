```lean
section EqualityKernel

def layoutK {A : Type} [CommRing A] {r : ℕ} (u : Fin r → A)
    (e : Fin r → Bool) : A := ∏ i, if e i then u i else 1 - u i

theorem layoutK_regroup {A : Type} [CommRing A] {r : ℕ} (u v : Fin r → A) :
    (∑ e : Fin r → Bool, layoutK u e * layoutK v e) =
      ∏ i, ((1 - u i) * (1 - v i) + u i * v i) := by
  classical
  let f (i : Fin r) (b : Bool) : A :=
    (if b then u i else 1 - u i) * (if b then v i else 1 - v i)
  calc
    _ = ∑ e : Fin r → Bool, ∏ i, f i (e i) := by
      exact Finset.sum_congr rfl fun e _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i, ∑ b : Bool, f i b := by rw [Fintype.prod_sum]
    _ = _ := by simp [f, Fintype.sum_bool, add_comm]

theorem layoutK_bits {F : Type} [Field F] {r : ℕ} (a e : Fin r → Bool) :
    layoutK (fun i => if a i then (1 : F) else 0) e =
      if a = e then 1 else 0 := by
  classical
  by_cases h : a = e
  · subst e
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases hi : a i <;> simp [hi]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ e i := by
      by_contra! hh
      exact h (funext hh)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hb : e i <;> simp_all

theorem layoutK_identity {F : Type} [Field F] {r : ℕ} (a b : Fin r → Bool) :
    (∑ e : Fin r → Bool,
      layoutK (fun i => if a i then (1 : F) else 0) e *
      layoutK (fun i => if b i then (1 : F) else 0) e) =
      if a = b then 1 else 0 := by
  classical
  simp [layoutK_bits, ite_mul, eq_comm]

theorem layout_delta_surjective {F I S : Type} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup S] [Module F S] (L : S →ₗ[F] (I → F)) (a : I → S)
    (ha : ∀ i j, L (a i) j = if i = j then 1 else 0) : Function.Surjective L := by
  intro v
  refine ⟨∑ i, v i • a i, ?_⟩
  ext j
  simp [map_sum, Finset.sum_apply, Pi.smul_apply, ha, mul_ite]

#check LinearMap.finrank_le_finrank_of_surjective
#check Module.finrank_pi
#check Module.finrank_pi_fintype
#check LinearMap.mulRight
#check LinearMap.pi

end EqualityKernel
```
