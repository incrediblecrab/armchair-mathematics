```lean
def TriNear (K : Type) [Field K] (m t : ℕ) : Prop :=
  ∃ (ports : (Fin 3 → Fin m) → Finset (Fin m × Fin 3))
    (D : (Fin 3 → Fin m) → (Fin m × Fin 3) → K)
    (B : (Fin 3 → Fin m) → Fin t → K) (A : Fin t → (Fin m × Fin 3) → K),
    (∀ e, (ports e).card ≤ 2) ∧ (∀ e w, w ∉ ports e → D e w = 0) ∧
    ∀ e w, (if w.1 = e w.2 then 1 else 0) - D e w = ∑ j, B e j * A j w

theorem tri_near_upper (K : Type) [Field K] (m : ℕ) : TriNear K m m := by
  classical
  refine ⟨fun e => {(e 0, 0), (e 1, 1)},
    fun e w => if w.2 = 2 then 0 else if w.1 = e w.2 then 1 else 0,
    fun e j => if e 2 = j then 1 else 0,
    fun j w => if w.1 = j ∧ w.2 = 2 then 1 else 0, ?_, ?_, ?_⟩
  · intro e
    exact (Finset.card_insert_le _ _).trans (by simp)
  · rintro e ⟨i,p⟩ h
    fin_cases p <;> simp_all
  · rintro e ⟨i,p⟩
    fin_cases p <;> simp [eq_comm]

theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

theorem tri_syndrome_split {U T S R : Type} [Fintype U] [Fintype T]
    [AddCommGroup S] [DecidableEq S] [DecidableEq T] [AddCommMonoid R]
    (D : U → S) (B : U → T) (A : T → S) (b : S) (w : U → R) :
    (∑ u, if D u + A (B u) = b then w u else 0) =
      ∑ q, ∑ u, if B u = q ∧ D u = b - A q then w u else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (B u)]
  · simp [eq_sub_iff_add_eq]
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

#check MvPolynomial.homogeneousComponent
#check MvPolynomial.IsHomogeneous.prod
#check MvPolynomial.isHomogeneous_X
#check MvPolynomial.IsHomogeneous.homogeneousComponent
#check MvPolynomial.homogeneousComponent_of_mem
#check MvPolynomial.homogeneousComponent_monomial
```
