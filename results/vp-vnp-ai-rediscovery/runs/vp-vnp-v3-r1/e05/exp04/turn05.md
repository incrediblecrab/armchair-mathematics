```lean
section KernelLayout

def cutKernel {A : Type} [CommRing A] {r : ℕ} (u : Fin r → A)
    (e : Fin r → Bool) : A := ∏ i, if e i then u i else 1 - u i

theorem cutKernel_regroup {A : Type} [CommRing A] {r : ℕ} (u v : Fin r → A) :
    (∑ e : Fin r → Bool, cutKernel u e * cutKernel v e) =
      ∏ i, ((1 - u i) * (1 - v i) + u i * v i) := by
  classical
  let f (i : Fin r) (b : Bool) : A :=
    (if b then u i else 1 - u i) * (if b then v i else 1 - v i)
  calc
    _ = ∑ e : Fin r → Bool, ∏ i, f i (e i) := by
      exact Finset.sum_congr rfl fun e _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i, ∑ b : Bool, f i b := by rw [Fintype.prod_sum]
    _ = _ := by simp [f, add_comm]

theorem cutKernel_bits {F : Type} [Field F] {r : ℕ} (a e : Fin r → Bool) :
    cutKernel (fun i => if a i then (1 : F) else 0) e =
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

theorem cutKernel_identity {F : Type} [Field F] {r : ℕ} (a b : Fin r → Bool) :
    (∑ e : Fin r → Bool,
      cutKernel (fun i => if a i then (1 : F) else 0) e *
      cutKernel (fun i => if b i then (1 : F) else 0) e) =
      if a = b then 1 else 0 := by
  classical
  simp only [cutKernel_bits]
  calc
    _ = (if a = a then (1 : F) else 0) * (if b = a then 1 else 0) := by
      apply Finset.sum_eq_single a
      · intro e _ he
        simp [Ne.symm he]
      · simp
    _ = _ := by
      by_cases h : a = b
      · subst b
        simp
      · simp [h, Ne.symm h]

def CutFactors {F S T : Type} [Field F] (D : Type) [Fintype D]
    (M : S → T → F) : Prop :=
  ∃ (u : S → D → F) (v : T → D → F), ∀ s t, M s t = ∑ d, u s d * v t d

theorem cutKernel_one_bit_width {F I S T : Type} [Field F] [Fintype I]
    (u : S → Bool → F) (c : T → Bool × I → F) :
    CutFactors Bool (fun s t => ∑ e : Bool × I, u s e.1 * c t e) := by
  refine ⟨u, fun t b => ∑ i, c t (b, i), fun s t => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

theorem cutKernel_disjoint_width {F I J S T : Type} [Field F] [Fintype I] [Fintype J]
    (u : S → I → F) (c : T → J → F) :
    CutFactors (Fin 1) (fun s t => ∑ e : I × J, u s e.1 * c t e.2) := by
  refine ⟨fun s _ => ∑ i, u s i, fun t _ => ∑ j, c t j, fun s t => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cutKernel_probe_bound {F J : Type} [Field F] [Fintype J]
    (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra F (E j)]
    [∀ j, FiniteDimensional F (E j)] (r : ℕ)
    (p q : (Fin r → Bool) → ∀ j, E j)
    (L : (∀ j, E j) →ₗ[F] F)
    (h : ∀ a b, L (p a * q b) = ∑ e : Fin r → Bool,
      cutKernel (fun i => if a i then (1 : F) else 0) e *
      cutKernel (fun i => if b i then (1 : F) else 0) e) :
    2 ^ r ≤ ∑ j, Module.finrank F (E j) := by
  classical
  let T : (∀ j, E j) →ₗ[F] ((Fin r → Bool) → F) :=
    LinearMap.pi fun b => L.comp (LinearMap.mulRight F (q b))
  have delta (a b : Fin r → Bool) : T (p a) b = if a = b then 1 else 0 := by
    change L (p a * q b) = _
    rw [h, cutKernel_identity]
  have hs : Function.Surjective T := by
    intro v
    refine ⟨∑ a, v a • p a, ?_⟩
    ext b
    simp [map_sum, Finset.sum_apply, Pi.smul_apply, delta, mul_ite]
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at hd
  simpa using hd

end KernelLayout
```
