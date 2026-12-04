```lean
namespace FaceShell

def faceWeight {ι : Type*} (B : Finset ι) (y x : Cube ι) : ℝ :=
  ∏ i ∈ B, if x i = y i then 1 else 0

def foot {ι : Type*} [Fintype ι] (z x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ z i)

private theorem le_degree {ι : Type*} [Fintype ι] {f : Cube ι → ℝ}
    {s : Finset ι} (h : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem high_zero {ι : Type*} [Fintype ι] {f : Cube ι → ℝ}
    {s : Finset ι} (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  by_contra hn
  exact h.not_ge (le_degree hn)

private theorem coeff_add {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => f x + g x) s = fourierCoeff f s + fourierCoeff g s := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
    Finset.sum_add_distrib, mul_add]

private theorem coeff_bit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    fourierCoeff (fun x => sign (x i) * f x) s =
      fourierCoeff f (if i ∈ s then s.erase i else insert i s) := by
  simp only [coeffAvg (inferInstance : Fintype (Cube ι))]
  apply congrArg average
  funext x
  by_cases hi : i ∈ s
  · rw [if_pos hi, ch_split hi x]
    calc
      _ = (sign (x i) * sign (x i)) * (f x * character (s.erase i) x) := by ring
      _ = _ := by rw [pack_sign_sq, one_mul]
  · rw [if_neg hi, ch_ins hi x]
    ring

private theorem pin_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (i : ι) (b : Bool) :
    fourierDegree (fun x => (if x i = b then (1 : ℝ) else 0) * f x) ≤
      fourierDegree f + 1 := by
  classical
  have he : (fun x : Cube ι => (if x i = b then (1 : ℝ) else 0) * f x) =
      fun x => (1/2 : ℝ) * f x + (sign b / 2) * (sign (x i) * f x) := by
    funext x
    cases hx : x i <;> cases b <;> norm_num [sign, hx] <;> ring
  apply Finset.sup_le
  intro s hs
  by_contra! hh
  have h₁ : fourierDegree f < s.card := by omega
  have h₂ : fourierDegree f < (if i ∈ s then s.erase i else insert i s).card := by
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      have := Finset.card_erase_add_one hi
      omega
    · rw [if_neg hi, Finset.card_insert_of_notMem hi]
      omega
  apply (Finset.mem_filter.mp hs).2
  rw [he, coeff_add, pack_coeff_scale, pack_coeff_scale, coeff_bit,
    high_zero h₁, high_zero h₂, mul_zero, mul_zero, add_zero]

private theorem face_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (y : Cube ι) (B : Finset ι) :
    fourierDegree (fun x => faceWeight B y x * f x) ≤ fourierDegree f + B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [faceWeight]
  | @insert i B hi ih =>
    have he (x : Cube ι) : faceWeight (insert i B) y x * f x =
        (if x i = y i then (1 : ℝ) else 0) * (faceWeight B y x * f x) := by
      simp only [faceWeight, Finset.prod_insert hi, mul_assoc]
    simp only [he, Finset.card_insert_of_notMem hi]
    have hh := pin_degree (fun x => faceWeight B y x * f x) i (y i)
    exact hh.trans (by omega)

private theorem second_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (y : Cube ι) (B : Finset ι)
    (hy : f y ≠ 0) (hd : fourierDegree f + B.card < Fintype.card ι) :
    ∃ x, f x ≠ 0 ∧ x ≠ y ∧ ∀ i ∈ B, x i = y i := by
  classical
  by_contra hn
  let F (x : Cube ι) := faceWeight B y x * f x
  have hF : fourierDegree F ≤ fourierDegree f + B.card := face_degree f y B
  have hz := high_zero (f := F) (s := Finset.univ)
    (by simpa only [Finset.card_univ] using hF.trans_lt hd)
  rw [coeffAvg (inferInstance : Fintype (Cube ι)), average] at hz
  have hsum : ∑ x, F x * character Finset.univ x = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by positivity)
  have off (x : Cube ι) (_ : x ∈ Finset.univ) (hxy : x ≠ y) :
      F x * character Finset.univ x = 0 := by
    by_cases hf : f x = 0
    · simp [F, hf]
    · have he : ¬ ∀ i ∈ B, x i = y i := fun h => hn ⟨x, hf, hxy, h⟩
      push_neg at he
      obtain ⟨i, hi, hx⟩ := he
      have hw : faceWeight B y x = 0 := Finset.prod_eq_zero hi (if_neg hx)
      simp [F, hw]
  rw [Finset.sum_eq_single y off (by simp)] at hsum
  have hyF : F y = f y := by simp [F, faceWeight]
  rw [hyF] at hsum
  have hc := (mul_eq_zero.mp hsum).resolve_left hy
  have hsq := cut_char_self (Finset.univ : Finset ι) y
  rw [hc, zero_mul] at hsq
  exact zero_ne_one hsq

private theorem lower_neighbor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z y : Cube ι) (hy : f y ≠ 0)
    (hbig : fourierDegree f < (foot z y).card) :
    ∃ x, f x ≠ 0 ∧ x ≠ y ∧ foot z x ⊆ foot z y ∧
      (foot z y).card ≤ (foot z x).card + (fourierDegree f + 1) := by
  classical
  obtain ⟨A, hA, hc⟩ : ∃ A ⊆ foot z y, A.card = fourierDegree f + 1 :=
    Finset.exists_subset_card_eq (Nat.succ_le_of_lt hbig)
  let B : Finset ι := Finset.univ \ A
  have hd : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ hi hb => (Finset.mem_sdiff.mp hb).2 hi
  have hu : A ∪ B = Finset.univ := by ext i; by_cases h : i ∈ A <;> simp [B, h]
  have hsize := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ, hc] at hsize
  obtain ⟨x, hx, hxy, hb⟩ := second_point f y B hy (by omega)
  have fixed (i : ι) (hi : i ∉ A) : x i = y i :=
    hb i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
  have mem (v : Cube ι) (i : ι) : i ∈ foot z v ↔ v i ≠ z i := by simp [foot]
  refine ⟨x, hx, hxy, ?_, ?_⟩
  · intro i hi
    by_cases ha : i ∈ A
    · exact hA ha
    · exact (mem y i).mpr (fun he => (mem x i).mp hi ((fixed i ha).trans he))
  · have hh : foot z y ⊆ foot z x ∪ A := by
      intro i hi
      by_cases ha : i ∈ A
      · exact Finset.mem_union.mpr (Or.inr ha)
      · exact Finset.mem_union.mpr (Or.inl ((mem x i).mpr
          (fun he => (mem y i).mp hi ((fixed i ha).symm.trans he))))
    have h := (Finset.card_le_card hh).trans (Finset.card_union_le (foot z x) A)
    simpa only [hc] using h

theorem rank_cap_on_layers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (layer : Cube ι → ℕ)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (y : Cube ι) (hy : f y ≠ 0) :
    (foot z y).card + 1 ≤ (layer y + 1) * (fourierDegree f + 1) := by
  have aux (j : ℕ) : ∀ v, layer v = j → f v ≠ 0 →
      (foot z v).card + 1 ≤ (j + 1) * (fourierDegree f + 1) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro v hv hnv
      by_cases hs : (foot z v).card ≤ fourierDegree f
      · have hm := Nat.mul_le_mul_right (fourierDegree f + 1) (show 1 ≤ j + 1 by omega)
        simp only [one_mul] at hm
        omega
      · obtain ⟨u, hnu, huv, hsub, hgap⟩ :=
          lower_neighbor f z v hnv (Nat.lt_of_not_ge hs)
        have hlt : layer u < j := (inc u v hnu hnv hsub huv).trans_eq hv
        have h₁ := ih (layer u) hlt u rfl hnu
        have h₂ := Nat.mul_le_mul_right (fourierDegree f + 1) (Nat.succ_le_of_lt hlt)
        rw [Nat.add_mul, one_mul]
        omega
  exact aux (layer y) y rfl hy

private theorem foot_opp {ι : Type*} [Fintype ι] [DecidableEq ι] (z x : Cube ι) :
    foot (fun i => !(z i)) x = Finset.univ \ foot z x := by
  ext i
  cases hx : x i <;> cases hz : z i <;> simp [foot, hx, hz]

theorem layered_dimension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (h : ℕ) (layer : Cube ι → ℕ)
    (cap : ∀ x, f x ≠ 0 → layer x < h)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (y : Cube ι) (hy : f y ≠ 0) :
    Fintype.card ι + 2 ≤ (h + 1) * (fourierDegree f + 1) := by
  classical
  let rev (x : Cube ι) := h - 1 - layer x
  have rinc : ∀ x v, f x ≠ 0 → f v ≠ 0 →
      foot (fun i => !(z i)) x ⊆ foot (fun i => !(z i)) v →
      x ≠ v → rev x < rev v := by
    intro x v hx hv hs hne
    simp only [foot_opp] at hs
    have hs' : foot z v ⊆ foot z x := by
      intro i hi
      by_contra hn
      exact (Finset.mem_sdiff.mp (hs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))).2 hi
    have hh := inc v x hv hx hs' (Ne.symm hne)
    have hc := cap x hx
    dsimp [rev]
    omega
  have h₁ := rank_cap_on_layers f z layer inc y hy
  have h₂ := rank_cap_on_layers f (fun i => !(z i)) rev rinc y hy
  rw [foot_opp, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ] at h₂
  have he : (layer y + 1) + (rev y + 1) = h + 1 := by
    have := cap y hy
    dsimp [rev]
    omega
  have hh := add_le_add h₁ h₂
  rw [← Nat.add_mul, he] at hh
  have hc := Finset.card_le_univ (foot z y)
  omega

noncomputable def pivot {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (x : Cube (Fin n)) : ℝ :=
  (f (Fin.cons false x) - f (Fin.cons true x)) / 2

private def tailMask {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  s.map (Fin.succEmb n)

private theorem zero_out {n : ℕ} (s : Finset (Fin n)) : 0 ∉ tailMask s := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero a ha

private def splitPoint (n : ℕ) : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) :=
  { toFun := fun x => (x 0, fun i => x i.succ)
    invFun := fun z => Fin.cons z.1 z.2
    left_inv := by
      intro x
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    right_inv := by intro z; cases z; rfl }

private theorem pivot_coeff {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (pivot f) s = fourierCoeff f (insert 0 (tailMask s)) := by
  classical
  let e := splitPoint n
  let G (z : Bool × Cube (Fin n)) := f (Fin.cons z.1 z.2) * (sign z.1 * character s z.2)
  have hm (x : Cube (Fin (n+1))) :
      character (tailMask s) x = character s (fun i => x i.succ) := by
    simp [tailMask, character, Finset.prod_map]
  have he (x : Cube (Fin (n+1))) :
      G (e x) = f x * character (insert 0 (tailMask s)) x := by
    change f (e.symm (e x)) * (sign (x 0) * character s (fun i => x i.succ)) = _
    rw [e.symm_apply_apply, ch_ins (zero_out s) x, hm]
  have hs : (∑ x, f x * character (insert 0 (tailMask s)) x) =
      2 * ∑ x, pivot f x * character s x := calc
    _ = ∑ x, G (e x) := Finset.sum_congr rfl fun x _ => (he x).symm
    _ = ∑ z, G z := e.sum_comp G
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp [G, pivot, sign] <;> ring
  have hc : Fintype.card (Cube (Fin (n+1))) = 2 * Fintype.card (Cube (Fin n)) := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr e
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))),
    coeffAvg (inferInstance : Fintype (Cube (Fin (n+1))))]
  unfold average
  rw [hc, hs, Nat.cast_mul, Nat.cast_ofNat]
  have hp : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  field_simp [hp] <;> ring

private theorem singleton_sq_arity {m : ℕ} (f : Cube (Fin m) → ℝ) (hf : IsBoolean f) :
    (singletonSum f)^2 ≤ (m : ℝ) := by
  classical
  let e : Fin m ↪ Finset (Fin m) :=
    ⟨fun i => {i}, by intro i j h; simpa using h⟩
  have hb := cut_bessel f hf (Finset.univ.map e)
  rw [Finset.sum_map] at hb
  change (∑ i, (fourierCoeff f {i})^2) ≤ 1 at hb
  have hc : (singletonSum f)^2 ≤ (m : ℝ) * ∑ i, (fourierCoeff f {i})^2 := by
    simpa [singletonSum, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ => (1 : ℝ)) (fun i => fourierCoeff f {i})
  exact hc.trans (by simpa using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℝ) ≤ m))

/-- A nonzero singleton whose pivotal assignments have chain height at most
`h` gives a dimension-independent bound, without assuming monotonicity. -/
theorem layered_pivot_bound {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (hf : IsBoolean f)
    (h₀ : fourierCoeff f {0} ≠ 0) (z : Cube (Fin n)) (h : ℕ)
    (layer : Cube (Fin n) → ℕ)
    (cap : ∀ x, pivot f x ≠ 0 → layer x < h)
    (inc : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) :
    n + 2 ≤ (h+1) * fourierDegree f ∧
      (singletonSum f)^2 + 1 ≤ ((h : ℝ)+1) * fourierDegree f := by
  classical
  have hpos : 1 ≤ fourierDegree f := by simpa using le_degree h₀
  have hd : fourierDegree (pivot f) ≤ fourierDegree f - 1 := by
    apply Finset.sup_le
    intro s hs
    have hn := (Finset.mem_filter.mp hs).2
    rw [pivot_coeff] at hn
    have hh := le_degree hn
    rw [Finset.card_insert_of_notMem (zero_out s)] at hh
    simp only [tailMask, Finset.card_map] at hh
    omega
  have hg : fourierCoeff (pivot f) ∅ ≠ 0 := by
    simpa only [pivot_coeff, tailMask, Finset.map_empty, Finset.insert_empty_eq] using h₀
  obtain ⟨y, hy⟩ : ∃ y, pivot f y ≠ 0 := by
    by_contra! he
    apply hg
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
    simp [he]
  have hh := layered_dimension (pivot f) z h layer cap inc y hy
  rw [Fintype.card_fin] at hh
  have hn := hh.trans (Nat.mul_le_mul_left (h+1)
    (show fourierDegree (pivot f) + 1 ≤ fourierDegree f by omega))
  refine ⟨hn, ?_⟩
  have hn' : (n : ℝ) + 2 ≤ ((h : ℝ) + 1) * fourierDegree f := by exact_mod_cast hn
  have hs := singleton_sq_arity f hf
  rw [Nat.cast_add, Nat.cast_one] at hs
  linarith

end FaceShell
```
