```lean
open scoped BigOperators

private theorem thin_nonnegative_columns {A K : Type} [Fintype A] [Fintype K]
    (v : A → K → ℝ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ u : A → ℝ, (∀ a, 0 ≤ u a) ∧
      (∀ k, ∑ a, u a * v a k = ∑ a, w a * v a k) ∧
      (Finset.univ.filter fun a => 0 < u a).card ≤ Fintype.card K := by
  classical
  let Good (u : A → ℝ) :=
    (∀ a, 0 ≤ u a) ∧ ∀ k, ∑ a, u a * v a k = ∑ a, w a * v a k
  let Pn (n : ℕ) := ∃ u : A → ℝ, Good u ∧
    (Finset.univ.filter fun a => 0 < u a).card = n
  have hex : ∃ n, Pn n := ⟨_, w, ⟨hw, fun _ => rfl⟩, rfl⟩
  obtain ⟨u, hgood, hnum⟩ := Nat.find_spec hex
  obtain ⟨hu, he⟩ := hgood
  refine ⟨u, hu, he, ?_⟩
  let S := Finset.univ.filter fun a => 0 < u a
  change S.card ≤ Fintype.card K
  by_contra! hlarge
  let col : S → K → ℝ := fun a => v a.val
  have hdep : ¬ LinearIndependent ℝ col := by
    intro h
    have hle := h.fintype_card_le_finrank
    have : S.card ≤ Fintype.card K := by simpa using hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨c, hc, b, hb⟩ := hdep
  have hdir : ∃ d : S → ℝ, ∑ a, d a • col a = 0 ∧ ∃ j, 0 < d j := by
    by_cases h : 0 < c b
    · exact ⟨c, hc, b, h⟩
    · refine ⟨fun a => -c a, ?_, b, by rcases lt_or_gt_of_ne hb with h' | h' <;> linarith⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  obtain ⟨d, hd, j, hj⟩ := hdir
  let D (a : A) := if h : a ∈ S then d ⟨a, h⟩ else 0
  have hzero (k : K) : ∑ a, D a * v a k = 0 := by
    calc
      _ = ∑ a ∈ S, D a * v a k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp [D, ha]
      _ = ∑ a : S, d a * v a.val k := by
        rw [← Finset.sum_attach S (fun a => D a * v a k)]
        exact Finset.sum_congr rfl fun a _ => by simp [D, a.property]
      _ = 0 := by
        simpa [Finset.sum_apply, col] using congrFun hd k
  let H := Finset.univ.filter fun a => 0 < D a
  have hH : H.Nonempty := ⟨j.val, by simpa [H, D, j.property] using hj⟩
  obtain ⟨b, hbH, hbmin⟩ := H.exists_min_image (fun a => u a / D a) hH
  have hbD : 0 < D b := (Finset.mem_filter.mp hbH).2
  let t := u b / D b
  have ht : 0 ≤ t := div_nonneg (hu _) hbD.le
  let z (a : A) := u a - t * D a
  have hz (a : A) : 0 ≤ z a := by
    apply sub_nonneg.mpr
    by_cases ha : 0 < D a
    · exact (le_div_iff₀ ha).mp (hbmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt ha)).trans (hu a)
  have hzsum (k : K) : ∑ a, z a * v a k = ∑ a, w a * v a k := by
    simp only [z, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hzero, mul_zero, sub_zero, he]
  let T := Finset.univ.filter fun a => 0 < z a
  have hsub : T ⊆ S := by
    intro a ha
    by_contra h
    have hp := (Finset.mem_filter.mp ha).2
    have hn : ¬0 < u a := by simpa [S] using h
    simpa [z, D, h, hn] using hp
  have hbS : b ∈ S := by
    by_contra h
    simp [D, h] at hbD
  have hbT : b ∉ T := by simp [T, z, t, div_mul_cancel₀ _ hbD.ne']
  have hlt : T < S := lt_of_le_of_ne hsub (fun e => hbT (e ▸ hbS))
  have hsmall : Pn T.card := ⟨z, ⟨hz, hzsum⟩, rfl⟩
  have hmin := Nat.find_min' hex hsmall
  have hlt' := Finset.card_lt_card hlt
  change S.card = Nat.find hex at hnum
  omega

/-- A fractional packing of rank at most `k` and mass `W` can be replaced
by one of exactly the same mass on at most `k * W + 1` blocks, regardless
of the original dimension. Nonnegative slack columns account for the unused
coordinate capacities, so only *tight* coordinates count against support. -/
theorem fractional_packing_sparse {I J : Type} [Fintype I] [Fintype J]
    (B : J → Finset I) (k : ℕ) (hB : ∀ j, (B j).card ≤ k)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧
      (∀ i, (∑ j, if i ∈ B j then u j else 0) ≤ 1) ∧
      (∑ j, u j) = ∑ j, w j ∧
      ((Finset.univ.filter fun j => 0 < u j).card : ℝ) ≤
        (k : ℝ) * (∑ j, w j) + 1 := by
  classical
  let load (u : J → ℝ) (i : I) := ∑ j, if i ∈ B j then u j else 0
  let col : J ⊕ I → Option I → ℝ
    | .inl _, none => 1
    | .inl j, some i => if i ∈ B j then 1 else 0
    | .inr _, none => 0
    | .inr a, some i => if a = i then 1 else 0
  let p : J ⊕ I → ℝ := Sum.elim w (fun i => 1 - load w i)
  have hp (a) : 0 ≤ p a := by
    cases a with
    | inl j => exact hw j
    | inr i => exact sub_nonneg.mpr (hcap i)
  obtain ⟨z, hz, he, hn⟩ := thin_nonnegative_columns col p hp
  let u (j : J) := z (.inl j)
  let v (i : I) := z (.inr i)
  have hmass : ∑ j, u j = ∑ j, w j := by
    simpa [u, col, p, Fintype.sum_sum_type] using he none
  have hfill (i : I) : load u i + v i = 1 := by
    have h := he (some i)
    simpa [load, col, p, u, v, Fintype.sum_sum_type, mul_ite] using h
  have hcnt {X : Type} [Fintype X] (q : X → Prop) [DecidablePred q] :
      (Finset.univ.filter q).card = ∑ x : X, if q x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  let S := Finset.univ.filter fun j => 0 < u j
  let F := Finset.univ.filter fun i => 0 < v i
  let T := Finset.univ.filter fun i => ¬0 < v i
  have hsize : S.card + F.card ≤ Fintype.card I + 1 := by
    simpa only [S, F, hcnt, Fintype.sum_sum_type, u, v, Fintype.card_option] using hn
  have hpart : F.card + T.card = Fintype.card I := by
    simp only [F, T, hcnt, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : I, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : 0 < v i <;> simp [h]
      _ = _ := by simp
  have hst : S.card ≤ T.card + 1 := by omega
  have htight (i : I) (hi : i ∈ T) : load u i = 1 := by
    have h := (Finset.mem_filter.mp hi).2
    have hv : 0 ≤ v i := hz (.inr i)
    have := hfill i
    linarith
  have hT : (T.card : ℝ) ≤ ∑ i, load u i := by
    calc
      _ = ∑ _i ∈ T, (1 : ℝ) := by simp
      _ = ∑ i ∈ T, load u i := Finset.sum_congr rfl fun i hi => (htight i hi).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact Finset.sum_nonneg fun j _ => by
          by_cases h : i ∈ B j <;> simp [h, u, hz]
  have hload : ∑ i, load u i ≤ (k : ℝ) * ∑ j, w j := by
    calc
      _ = ∑ j, ∑ i, if i ∈ B j then u j else 0 := Finset.sum_comm
      _ = ∑ j, ((B j).card : ℝ) * u j := by
        apply Finset.sum_congr rfl
        intro j _
        simp [← Finset.sum_filter, nsmul_eq_mul]
      _ ≤ ∑ j, (k : ℝ) * u j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB j) (hz (.inl j))
      _ = _ := by rw [← Finset.mul_sum, hmass]
  refine ⟨u, fun j => hz (.inl j), fun i => ?_, hmass, ?_⟩
  · change load u i ≤ 1
    have := hfill i
    have hv : 0 ≤ v i := hz (.inr i)
    linarith
  · change (S.card : ℝ) ≤ _
    have hs : (S.card : ℝ) ≤ (T.card : ℝ) + 1 := by exact_mod_cast hst
    linarith
```
