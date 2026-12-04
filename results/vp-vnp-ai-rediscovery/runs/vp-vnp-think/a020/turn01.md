```lean
theorem quadratic_cube_probe_dimension
    {F A : Type} [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]
    {r : ℕ} (z : Fin r → A) (readout : A →ₗ[F] F)
    (hexact : ∀ a b c : Fin r → F,
      readout (∏ i, (algebraMap F A (a i) + algebraMap F A (b i) * z i +
        algebraMap F A (c i) * z i ^ 2)) =
      ∑ w : Fin r → Bool, ∏ i, (a i + b i * (if w i then 1 else 0) +
        c i * (if w i then 1 else 0) ^ 2)) :
    2 ^ r ≤ Module.finrank F A := by
  classical
  let u (b : Bool) : F := if b then 0 else 1
  let v (b : Bool) : F := if b then 1 else -1
  let L (e : Fin r → Bool) : A :=
    ∏ i, (algebraMap F A (u (e i)) + algebraMap F A (v (e i)) * z i)
  have entry (s t w : Bool) :
      u s * u t + (u s * v t + v s * u t) * (if w then 1 else 0) +
        (v s * v t) * (if w then 1 else 0) ^ 2 =
      (if s = w ∧ t = w then 1 else 0) := by
    cases s <;> cases t <;> cases w <;> simp [u, v] <;> ring
  have gram (e d : Fin r → Bool) :
      readout (L e * L d) = if e = d then 1 else 0 := by
    let a (i : Fin r) := u (e i) * u (d i)
    let b (i : Fin r) := u (e i) * v (d i) + v (e i) * u (d i)
    let c (i : Fin r) := v (e i) * v (d i)
    have hp : L e * L d =
        ∏ i, (algebraMap F A (a i) + algebraMap F A (b i) * z i +
          algebraMap F A (c i) * z i ^ 2) := by
      dsimp only [L]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [a, b, c, map_mul, map_add]
      ring
    have row (w : Fin r → Bool) :
        (∏ i, if e i = w i ∧ d i = w i then (1 : F) else 0) =
        if w = e ∧ e = d then 1 else 0 := by
      by_cases hw : w = e ∧ e = d
      · obtain ⟨hwe, hed⟩ := hw
        subst w
        subst d
        simp
      · rw [if_neg hw]
        have hn : ¬ ∀ i, e i = w i ∧ d i = w i := by
          intro h
          exact hw ⟨funext (fun i => (h i).1.symm),
            funext (fun i => (h i).1.trans (h i).2.symm)⟩
        obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp, hexact a b c]
    simp only [a, b, c, entry, row]
    by_cases he : e = d <;> simp [he]
  have hind : LinearIndependent F L := by
    apply Fintype.linearIndependent_iff.mpr
    intro k hk d
    calc
      k d = ∑ i, k i * readout (L i * L d) := by simp [gram, mul_ite]
      _ = readout ((∑ i, k i • L i) * L d) := by
        simp [Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
      _ = 0 := by rw [hk, zero_mul, map_zero]
  simpa using hind.fintype_card_le_finrank
```
