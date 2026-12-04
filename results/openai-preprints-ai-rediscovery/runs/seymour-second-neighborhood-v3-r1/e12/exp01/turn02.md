```lean
namespace BoundaryRepair

open Matrix

/-- A proper nonzero boundary vector cannot have strict gaps everywhere on
its positive support. This is the only minimality property used here. -/
def ProperObstruction {V : Type} [Fintype V] (M : Matrix V V ℚ) : Prop :=
  ∀ z : V → ℚ, (∀ i, 0 ≤ z i) → (∃ i, z i = 0) → (∃ i, 0 < z i) →
    ∃ i, 0 < z i ∧ (M *ᵥ z) i ≤ 0

theorem inverse_boundary {V : Type} [Fintype V] [DecidableEq V]
    (M B : Matrix V V ℚ) (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j)
    (w : V → ℚ) (hw : ∀ i, 0 < w i) (unit : ∀ i, (M *ᵥ w) i = 1)
    (minimal : ProperObstruction M) (v : V) (other : ∃ i : V, i ≠ v) :
    ∃ (m : ℚ) (z : V → ℚ) (d : V),
      m = B d v / w d ∧ (∀ i, B i v / w i ≤ m) ∧ 0 < m ∧ m ≤ 1 ∧
      (∀ i, z i = m * w i - B i v) ∧ (∀ i, 0 ≤ z i) ∧
      z d = 0 ∧ 0 < z v ∧
      ∀ i, (M *ᵥ z) i = m - (if i = v then 1 else 0) := by
  classical
  let c : V → ℚ := fun i => B i v
  have hc (i : V) : (M *ᵥ c) i = if i = v then 1 else 0 := by
    change (M * B) i v = _
    rw [hMB, Matrix.one_apply]
  have poscol : ∃ i, 0 < c i := by
    by_contra! h
    have e : c = 0 := funext fun i => le_antisymm (h i) (hB i v)
    simpa [e] using hc v
  obtain ⟨d, _, hd⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun i => B i v / w i) ⟨v, Finset.mem_univ _⟩
  let m := B d v / w d
  have hm (i : V) : B i v / w i ≤ m := hd i (Finset.mem_univ _)
  obtain ⟨k, hk⟩ := poscol
  have mp : 0 < m := (div_pos hk (hw k)).trans_le (hm k)
  let z : V → ℚ := m • w - c
  have zv (i : V) : z i = m * w i - B i v := rfl
  have hn (i : V) : 0 ≤ z i := by
    rw [zv]
    exact sub_nonneg.mpr ((div_le_iff₀ (hw i)).mp (hm i))
  have zd : z d = 0 := by
    rw [zv, sub_eq_zero]
    exact div_mul_cancel₀ _ (hw d).ne'
  have gap (i : V) : (M *ᵥ z) i = m - (if i = v then 1 else 0) := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change m * (M *ᵥ w) i - (M *ᵥ c) i = _
    rw [unit i, hc i, mul_one]
  have nz : ∃ i, 0 < z i := by
    by_contra! h
    have e : z = 0 := funext fun i => le_antisymm (h i) (hn i)
    obtain ⟨i, hi⟩ := other
    have bad := gap i
    simp [e, hi] at bad
    linarith
  obtain ⟨i, hi, hbad⟩ := minimal z hn ⟨d, zd⟩ nz
  have hiv : i = v := by
    by_contra ne
    rw [gap, if_neg ne, sub_zero] at hbad
    exact mp.not_ge hbad
  subst i
  rw [gap, if_pos rfl] at hbad
  exact ⟨m, z, d, rfl, hm, mp, by linarith, zv, hn, zd, hi, gap⟩

end BoundaryRepair
```
