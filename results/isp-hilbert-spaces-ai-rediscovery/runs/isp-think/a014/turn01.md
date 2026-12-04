```lean
/-- Taking `A k = T ^ k` and `depth j = j`, the matrix of every power
from the even probes to the odd probes has finite support. Thus on these
two closed spans its matrix coefficient is jointly weakly continuous on
bounded sets. The initial probes can be fixed in advance, and later probes
can be required to lie in prescribed algebraic orbit spans, provided those
spans are infinite-dimensional. This removes the moving-pair limit problem
on the selected spans; it does not assert anchored finite-block feasibility. -/
theorem finite_corner_probes_in_prescribed_submodules
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℕ → H →L[ℂ] H) (depth : ℕ → ℕ)
    (D : ℕ → Submodule ℂ H) (hD : ∀ n, ¬ FiniteDimensional ℂ (D n))
    {m : ℕ} (u : Fin m → H) (hu : Orthonormal ℂ u) :
    ∃ e : ℕ → H, (∀ i : Fin m, e i.val = u i) ∧ Orthonormal ℂ e ∧
      (∀ j, m ≤ j → e j ∈ D j) ∧
      ∀ i j : ℕ, i < j → m ≤ j → ∀ k ≤ depth j,
        inner ℂ (e i) (A k (e j)) = 0 ∧ inner ℂ (e j) (A k (e i)) = 0 := by
  classical
  have extendVec (n : ℕ) (g : Fin n → H) :
      ∃ z : H, z ∈ D n ∧ ‖z‖ = 1 ∧ ∀ i : Fin n, inner ℂ (g i) z = 0 ∧
        ∀ k ≤ depth n, inner ℂ (g i) (A k z) = 0 ∧
          inner ℂ z (A k (g i)) = 0 := by
    let I := Fin n ⊕ (Fin n × Fin (depth n + 1) × Bool)
    let L : I → H →L[ℂ] ℂ
      | Sum.inl i => innerSL ℂ (g i)
      | Sum.inr (i, k, false) => (innerSL ℂ (g i)).comp (A k.val)
      | Sum.inr (i, k, true) => innerSL ℂ (A k.val (g i))
    let Φ : D n →ₗ[ℂ] (I → ℂ) :=
      LinearMap.pi (fun t => (L t).toLinearMap.comp (D n).subtype)
    have hbad : ¬ Function.Injective Φ :=
      fun h => hD n (FiniteDimensional.of_injective Φ h)
    obtain ⟨x, y, heq, hne⟩ : ∃ x y : D n, Φ x = Φ y ∧ x ≠ y := by
      by_contra! hall
      apply hbad
      intro x y h
      exact hall x y h
    let w : D n := x - y
    have hw : w ≠ 0 := sub_ne_zero.mpr hne
    have hwΦ : Φ w = 0 := by
      change Φ (x - y) = 0
      rw [map_sub, heq, sub_self]
    let z : D n := (‖w‖ : ℂ)⁻¹ • w
    have hz : Φ z = 0 := by simp [z, hwΦ]
    have hzunit : ‖z‖ = 1 := by
      simp [z, norm_smul, Complex.norm_real, Real.norm_eq_abs, (norm_pos_iff.mpr hw).ne']
    have hL (t : I) : L t (z : H) = 0 := congrFun hz t
    refine ⟨(z : H), z.property, hzunit, fun i => ⟨hL (Sum.inl i), ?_⟩⟩
    intro k hk
    let d : Fin (depth n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have h := hL (Sum.inr (i, d, true))
    change inner ℂ (A k (g i)) (z : H) = 0 at h
    exact ⟨hL (Sum.inr (i, d, false)), inner_eq_zero_symm.mp h⟩
  let step (n : ℕ) (r : ∀ i : ℕ, i < n → H) : H :=
    if hn : n < m then u ⟨n, hn⟩
    else (extendVec n (fun i => r i.val i.isLt)).choose
  let e (n : ℕ) : H := Nat.strongRecOn (motive := fun _ => H) n step
  have hrec (n : ℕ) : e n = step n (fun i _ => e i) := by
    unfold e
    rw [Nat.strongRecOn_eq]
  have hinit (i : Fin m) : e i.val = u i := by
    simpa [step, i.isLt] using hrec i.val
  have hlate (n : ℕ) (hn : m ≤ n) :
      e n = (extendVec n (fun i : Fin n => e i.val)).choose := by
    simpa [step, not_lt_of_ge hn] using hrec n
  have htail (i j : ℕ) (hij : i < j) (hj : m ≤ j) :
      inner ℂ (e i) (e j) = 0 ∧ ∀ k ≤ depth j,
        inner ℂ (e i) (A k (e j)) = 0 ∧ inner ℂ (e j) (A k (e i)) = 0 := by
    rw [hlate j hj]
    exact (extendVec j (fun l : Fin j => e l.val)).choose_spec.2.2 ⟨i, hij⟩
  have horth (i j : ℕ) (hij : i < j) : inner ℂ (e i) (e j) = 0 := by
    by_cases hj : j < m
    · let a : Fin m := ⟨i, lt_trans hij hj⟩
      let b : Fin m := ⟨j, hj⟩
      have hab : a ≠ b := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      change inner ℂ (e a.val) (e b.val) = 0
      rw [hinit a, hinit b]
      exact hu.2 hab
    · exact (htail i j hij (by omega)).1
  refine ⟨e, hinit, ⟨?_, ?_⟩, ?_, fun i j hij hj => (htail i j hij hj).2⟩
  · intro j
    by_cases hj : j < m
    · exact (congrArg (fun v : H => ‖v‖) (hinit ⟨j, hj⟩)).trans (hu.1 ⟨j, hj⟩)
    · rw [hlate j (by omega)]
      exact (extendVec j _).choose_spec.2.1
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact horth i j h
    · exact inner_eq_zero_symm.mp (horth j i h)
  · intro j hj
    rw [hlate j hj]
    exact (extendVec j _).choose_spec.1
```
