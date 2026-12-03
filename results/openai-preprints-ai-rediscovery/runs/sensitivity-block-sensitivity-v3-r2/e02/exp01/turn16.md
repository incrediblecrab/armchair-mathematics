```lean
theorem wRound_packing {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (B : J → I → Bool) (w : J → ℝ) {T : ℝ}
    (hB : ∀ j, f (B j) = true) (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => B j i = true), w j) ≤ 1)
    (hgap : T < ∑ j, w j) :
    ∃ (m d : ℕ) (A : Fin m → I → Bool), 0 < d ∧
      (∀ p, f (A p) = true) ∧
      (∀ i, (Finset.univ.filter fun p => A p i = true).card ≤ d) ∧
      (d : ℝ) * T < m := by
  classical
  have hδ : 0 < (∑ j, w j) - T := sub_pos.mpr hgap
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 ((Fintype.card J : ℝ) / ((∑ j, w j) - T)))
  have hd' : (0 : ℝ) < d := lt_of_le_of_lt (le_max_left _ _) hd
  have herr : (Fintype.card J : ℝ) < (d : ℝ) * ((∑ j, w j) - T) :=
    (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hd)
  let c (j : J) : ℕ := ⌊(d : ℝ) * w j⌋₊
  have hlo (j : J) : (c j : ℝ) ≤ (d : ℝ) * w j :=
    Nat.floor_le (mul_nonneg hd'.le (hw j))
  have hhi (j : J) : (d : ℝ) * w j ≤ (c j : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have htotal : (d : ℝ) * (∑ j, w j) ≤ (∑ j, (c j : ℝ)) + Fintype.card J := by
    simpa [Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhi j)
  let S (i : I) := Finset.univ.filter fun j => B j i = true
  have hcnt (i : I) : ∑ j ∈ S i, c j ≤ d := by
    have H : (∑ j ∈ S i, (c j : ℝ)) ≤ d := calc
      _ ≤ ∑ j ∈ S i, (d : ℝ) * w j := Finset.sum_le_sum (fun j _ => hlo j)
      _ = (d : ℝ) * (∑ j ∈ S i, w j) := (Finset.mul_sum ..).symm
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (hcap i) hd'.le
      _ = _ := mul_one _
    exact_mod_cast H
  let m := Fintype.card (Σ j : J, Fin (c j))
  let e : Fin m ≃ (Σ j : J, Fin (c j)) := (Fintype.equivFin _).symm
  let A (p : Fin m) := B (e p).1
  refine ⟨m, d, A, by exact_mod_cast hd', fun p => hB _, ?_, ?_⟩
  · intro i
    let D := Finset.univ.filter (fun p : Fin m => A p i = true)
    let lift (p : ↥D) : Σ j : ↥(S i), Fin (c j.val) :=
      ⟨⟨(e p.val).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.property).2⟩⟩, (e p.val).2⟩
    let forget (z : Σ j : ↥(S i), Fin (c j.val)) : Σ j : J, Fin (c j) :=
      ⟨z.1.val, z.2⟩
    have hinj : Function.Injective lift := by
      intro p q he
      exact Subtype.ext (e.injective (congrArg forget he))
    have hcard := Fintype.card_le_of_injective lift hinj
    apply le_trans _ (hcnt i)
    simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_coe_sort] using hcard
  · have hm : m = ∑ j, c j := by simp [m, Fintype.card_sigma]
    rw [hm, Nat.cast_sum]
    nlinarith only [htotal, herr]
```
