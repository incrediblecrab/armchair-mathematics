```lean
namespace FaceShell

def faceWeight {ι : Type*} (B : Finset ι) (y x : Cube ι) : ℝ :=
  ∏ i ∈ B, if x i = y i then 1 else 0

def foot {ι : Type*} [Fintype ι] (z x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ z i)

private def AffineScore {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) : Prop :=
  ∃ c : ℝ, ∃ w : ι → ℝ, ∀ x, g x = c + ∑ i, w i * sign (x i)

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

private theorem degree_mul_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Cube ι → ℝ) (hg : AffineScore g) :
    fourierDegree (fun x => g x * f x) ≤ fourierDegree f + 1 := by
  classical
  obtain ⟨c, w, hw⟩ := hg
  have he : (fun x => g x * f x) =
      (fun x => c * f x + ∑ i, w i * (sign (x i) * f x)) := by
    funext x
    rw [hw x, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  apply Finset.sup_le
  intro s hs
  by_contra! hbig
  have hsmall : fourierDegree f < s.card := by omega
  apply (Finset.mem_filter.mp hs).2
  rw [he, coeff_add, pack_coeff_scale, high_zero hsmall, mul_zero, zero_add,
    pack_coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [pack_coeff_scale, coeff_bit]
  have ht : fourierDegree f < (if i ∈ s then s.erase i else insert i s).card := by
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      have := Finset.card_erase_add_one hi
      omega
    · rw [if_neg hi, Finset.card_insert_of_notMem hi]
      omega
  rw [high_zero ht, mul_zero]

private theorem degree_mul_many {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset τ) (g : τ → Cube ι → ℝ) (hg : ∀ a, AffineScore (g a))
    (f : Cube ι → ℝ) :
    fourierDegree (fun x => (∏ a ∈ U, g a x) * f x) ≤ fourierDegree f + U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    simp only [Finset.prod_insert ha, mul_assoc, Finset.card_insert_of_notMem ha]
    have h := degree_mul_affine (fun x => (∏ b ∈ U, g b x) * f x) (g a) (hg a)
    exact h.trans (by omega)

private theorem fixed_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : Cube ι) (i : ι) :
    AffineScore (fun x : Cube ι => if x i = y i then (1 : ℝ) else 0) := by
  refine ⟨1/2, fun j => if j = i then sign (y i)/2 else 0, ?_⟩
  intro x
  change (if x i = y i then (1 : ℝ) else 0) = 1/2 +
    ∑ j : ι, (if j = i then sign (y i)/2 else 0) * sign (x j)
  have hs : (∑ j : ι, (if j = i then sign (y i)/2 else 0) * sign (x j)) =
      sign (y i)/2 * sign (x i) := by simp [ite_mul]
  rw [hs]
  cases hx : x i <;> cases hy : y i <;> norm_num [sign, hx, hy]

private theorem second_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (y : Cube ι) (B : Finset ι)
    (hy : f y ≠ 0) (hd : fourierDegree f + B.card < Fintype.card ι) :
    ∃ x, f x ≠ 0 ∧ x ≠ y ∧ ∀ i ∈ B, x i = y i := by
  classical
  by_contra hn
  let F (x : Cube ι) := faceWeight B y x * f x
  have hF : fourierDegree F ≤ fourierDegree f + B.card :=
    degree_mul_many B (fun i x => if x i = y i then (1 : ℝ) else 0) (fixed_affine y) f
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
        have h₂ : (layer u + 1) * (fourierDegree f + 1) ≤ j * (fourierDegree f + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h₃ := h₁.trans h₂
        rw [Nat.add_mul, one_mul]
        omega
  exact aux (layer y) y rfl hy

private theorem foot_opp {ι : Type*} [Fintype ι] [DecidableEq ι] (z x : Cube ι) :
    foot (fun i => !(z i)) x = Finset.univ \ foot z x := by
  ext i
  cases hx : x i <;> cases hz : z i <;> simp [foot, hx, hz]

private theorem rank_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (h : ℕ) (layer : Cube ι → ℕ)
    (cap : ∀ x, f x ≠ 0 → layer x < h)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (y : Cube ι) (hy : f y ≠ 0) :
    (foot z y).card + 1 ≤ (layer y + 1) * (fourierDegree f + 1) ∧
    Fintype.card ι - (foot z y).card + 1 ≤ (h - layer y) * (fourierDegree f + 1) := by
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
  refine ⟨rank_cap_on_layers f z layer inc y hy, ?_⟩
  have he : rev y + 1 = h - layer y := by
    have := cap y hy
    dsimp [rev]
    omega
  simpa [foot_opp, Finset.card_sdiff, he] using
    rank_cap_on_layers f (fun i => !(z i)) rev rinc y hy

theorem layered_dimension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (h : ℕ) (layer : Cube ι → ℕ)
    (cap : ∀ x, f x ≠ 0 → layer x < h)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (y : Cube ι) (hy : f y ≠ 0) :
    Fintype.card ι + 2 ≤ (h + 1) * (fourierDegree f + 1) := by
  obtain ⟨h₁, h₂⟩ := rank_window f z h layer cap inc y hy
  have he : layer y + 1 + (h - layer y) = h + 1 := by have := cap y hy; omega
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

private theorem pivot_data {n : ℕ} (f : Cube (Fin (n+1)) → ℝ)
    (h₀ : fourierCoeff f {0} ≠ 0) :
    fourierDegree (pivot f) + 1 ≤ fourierDegree f ∧ fourierCoeff (pivot f) ∅ ≠ 0 := by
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
  have he : insert (0 : Fin (n+1)) (tailMask (∅ : Finset (Fin n))) = {0} := by
    ext i
    simp [tailMask]
  exact ⟨by omega, by rwa [pivot_coeff, he]⟩

private theorem point_of_mean {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hm : fourierCoeff f ∅ ≠ 0) : ∃ y, f y ≠ 0 := by
  classical
  by_contra! he
  apply hm
  rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  simp [he]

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

theorem layered_pivot_bound {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (hf : IsBoolean f)
    (h₀ : fourierCoeff f {0} ≠ 0) (z : Cube (Fin n)) (h : ℕ)
    (layer : Cube (Fin n) → ℕ)
    (cap : ∀ x, pivot f x ≠ 0 → layer x < h)
    (inc : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) :
    n + 2 ≤ (h+1) * fourierDegree f ∧
      (singletonSum f)^2 + 1 ≤ ((h : ℝ)+1) * fourierDegree f := by
  obtain ⟨hd, hm⟩ := pivot_data f h₀
  obtain ⟨y, hy⟩ := point_of_mean _ hm
  have hh := layered_dimension (pivot f) z h layer cap inc y hy
  rw [Fintype.card_fin] at hh
  have hn := hh.trans (Nat.mul_le_mul_left (h+1) hd)
  refine ⟨hn, ?_⟩
  have hn' : (n : ℝ) + 2 ≤ ((h : ℝ) + 1) * fourierDegree f := by exact_mod_cast hn
  have hs := singleton_sq_arity f hf
  rw [Nat.cast_add, Nat.cast_one] at hs
  linarith

private theorem radius_affine {ι : Type*} [Fintype ι] (z : Cube ι) (t : ℝ) :
    AffineScore (fun x => ((foot z x).card : ℝ) - t) := by
  classical
  refine ⟨(Fintype.card ι : ℝ)/2 - t, fun i => -(sign (z i)/2), ?_⟩
  intro x
  change ((foot z x).card : ℝ) - t = (Fintype.card ι : ℝ)/2 - t +
    ∑ i, (-(sign (z i)/2)) * sign (x i)
  have hc : ((foot z x).card : ℝ) = ∑ i : ι, if x i ≠ z i then (1 : ℝ) else 0 := by
    simp [foot, ← Finset.sum_filter]
  have hp (i : ι) : (if x i ≠ z i then (1 : ℝ) else 0) =
      1/2 + (-(sign (z i)/2)) * sign (x i) := by
    cases hx : x i <;> cases hz : z i <;> norm_num [sign, hx, hz]
  rw [hc]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem radius_char {ι : Type*} [DecidableEq ι] (s : Finset ι) (z x : Cube ι) :
    character s x =
      (-1 : ℝ)^(s.filter (fun i => x i ≠ z i)).card * character s z := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert i s hi ih =>
    rw [ch_ins hi x, ch_ins hi z, ih]
    cases hx : x i <;> cases hz : z i <;>
      simp [Finset.filter_insert, hx, hz, hi, sign, pow_succ] <;> ring

/-- A nonzero mean requires at least `arity + 1 - degree` occupied radii
about every corner, even for signed functions. -/
theorem rank_count {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ)
    (z : Cube ι) (U : Finset ℕ) (hm : fourierCoeff f ∅ ≠ 0)
    (cover : ∀ x, f x ≠ 0 → (foot z x).card ∈ U) :
    Fintype.card ι + 1 ≤ fourierDegree f + U.card := by
  classical
  let S (k : ℕ) := ∑ x : Cube ι, if (foot z x).card = k then f x else 0
  have htot : (∑ k ∈ U, S k) = ∑ x, f x := by
    dsimp only [S]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = 0
    · simp [hx]
    · rw [Finset.sum_eq_single (foot z x).card]
      · simp
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · exact fun hn => (hn (cover x hx)).elim
  obtain ⟨k, hk, hkn⟩ : ∃ k ∈ U, S k ≠ 0 := by
    by_contra! hz
    have he : (∑ x, f x) = 0 := htot.symm.trans (Finset.sum_eq_zero hz)
    apply hm
    rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
    simp [character, he]
  let p (j : ℕ) : ℝ := ∏ a ∈ U.erase k, ((j : ℝ) - (a : ℝ))
  have hp : p k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    apply sub_ne_zero.mpr
    exact_mod_cast (Ne.symm (Finset.mem_erase.mp ha).1)
  have off (x : Cube ι) (hx : (foot z x).card ≠ k) : p (foot z x).card * f x = 0 := by
    by_cases hf : f x = 0
    · rw [hf, mul_zero]
    · have hzero : p (foot z x).card = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hx, cover x hf⟩) (by simp)
      rw [hzero, zero_mul]
  let G (x : Cube ι) := p (foot z x).card * f x
  have hG : fourierDegree G ≤ fourierDegree f + (U.erase k).card :=
    degree_mul_many (U.erase k) (fun a x => ((foot z x).card : ℝ) - (a : ℝ))
      (fun a => radius_affine z (a : ℝ)) f
  have row (x : Cube ι) : G x * character Finset.univ x =
      (p k * ((-1 : ℝ)^k * character Finset.univ z)) *
        (if (foot z x).card = k then f x else 0) := by
    by_cases hx : (foot z x).card = k
    · have hχ : character Finset.univ x =
          (-1 : ℝ)^(foot z x).card * character Finset.univ z :=
        radius_char Finset.univ z x
      dsimp only [G]
      rw [if_pos hx, hχ, hx]
      ring
    · rw [if_neg hx, mul_zero]
      change (p (foot z x).card * f x) * _ = 0
      rw [off x hx, zero_mul]
  have hχn : character Finset.univ z ≠ 0 := by
    intro he
    have hh := cut_char_self Finset.univ z
    rw [he, zero_mul] at hh
    exact zero_ne_one hh
  have hn : fourierCoeff G Finset.univ ≠ 0 := by
    rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
    apply mul_ne_zero (by positivity)
    simp_rw [row]
    rw [← Finset.mul_sum]
    exact mul_ne_zero (mul_ne_zero hp (mul_ne_zero (pow_ne_zero _ (by norm_num)) hχn)) hkn
  have hfull := le_degree hn
  rw [Finset.card_univ] at hfull
  have her := Finset.card_erase_add_one hk
  omega

/-- Each of the `h` strata fits in a rank interval of width
`(h+1)(degree+1) - (arity+1)`. Compare their combined capacity to `rank_count`. -/
theorem layered_dimension_of_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (h : ℕ) (layer : Cube ι → ℕ)
    (cap : ∀ x, f x ≠ 0 → layer x < h)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (hm : fourierCoeff f ∅ ≠ 0) :
    (h+1) * (Fintype.card ι+1) + 1 ≤ (h*(h+1)+1) * (fourierDegree f+1) := by
  classical
  let N := Fintype.card ι + 1
  let D := fourierDegree f + 1
  let W := (h+1)*D - N
  let R := (Finset.range h).product (Finset.range W)
  let U := R.image (fun a : ℕ × ℕ => (a.1+1)*D - 1 - a.2)
  have hU (x : Cube ι) (hx : f x ≠ 0) : (foot z x).card ∈ U := by
    let r := (foot z x).card
    have hxcap := cap x hx
    obtain ⟨hl, hr⟩ := rank_window f z h layer cap inc x hx
    change r + 1 ≤ (layer x + 1)*D at hl
    change Fintype.card ι - r + 1 ≤ (h - layer x)*D at hr
    have hc : r ≤ Fintype.card ι := Finset.card_le_univ _
    have hs : (layer x + 1)*D + (h - layer x)*D = (h+1)*D := by
      rw [← Nat.add_mul, show layer x + 1 + (h - layer x) = h + 1 by omega]
    let δ := (layer x + 1)*D - (r + 1)
    have hδ : δ < W := by dsimp only [δ, W, N]; omega
    apply Finset.mem_image.mpr
    refine ⟨(layer x, δ), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hxcap, Finset.mem_range.mpr hδ⟩, ?_⟩
    change (layer x + 1)*D - 1 - δ = r
    dsimp only [δ]
    omega
  have hu : U.card ≤ h*W := calc
    U.card ≤ R.card := Finset.card_image_le
    _ = h*W := by simp [R]
  have hcnt := rank_count f z U hm hU
  have hred : N + 1 ≤ D + h*W := by dsimp only [N, D]; omega
  obtain ⟨y, hy⟩ := point_of_mean f hm
  have hN : N ≤ (h+1)*D := by
    have hh := layered_dimension f z h layer cap inc y hy
    dsimp only [N, D]
    omega
  have hWN : W + N = (h+1)*D := Nat.sub_add_cancel hN
  change (h+1)*N+1 ≤ (h*(h+1)+1)*D
  calc
    _ = h*N + (N+1) := by ring
    _ ≤ h*N + (D+h*W) := Nat.add_le_add_left hred _
    _ = h*(W+N)+D := by ring
    _ = _ := by rw [hWN]; ring

/-- On `N` inputs a pivot of nonzero mean and chain height at most `h`
forces `(h+1)N+1 ≤ (h²+h+1)deg(f)`. At height one this is `2N+1 ≤ 3deg(f)`. -/
theorem layered_pivot_refined {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (hf : IsBoolean f)
    (h₀ : fourierCoeff f {0} ≠ 0) (z : Cube (Fin n)) (h : ℕ)
    (layer : Cube (Fin n) → ℕ)
    (cap : ∀ x, pivot f x ≠ 0 → layer x < h)
    (inc : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) :
    (h+1)*(n+1)+1 ≤ (h*(h+1)+1)*fourierDegree f ∧
    ((h : ℝ)+1)*(singletonSum f)^2+1 ≤
      ((h : ℝ)*((h : ℝ)+1)+1)*fourierDegree f := by
  obtain ⟨hd, hm⟩ := pivot_data f h₀
  have hh := layered_dimension_of_mean (pivot f) z h layer cap inc hm
  rw [Fintype.card_fin] at hh
  have hn := hh.trans (Nat.mul_le_mul_left _ hd)
  refine ⟨hn, ?_⟩
  have hn' : ((h : ℝ)+1)*((n : ℝ)+1)+1 ≤
      ((h : ℝ)*((h : ℝ)+1)+1)*fourierDegree f := by exact_mod_cast hn
  have hs := singleton_sq_arity f hf
  rw [Nat.cast_add, Nat.cast_one] at hs
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (h : ℝ)+1)) 1).trans hn'

end FaceShell
```
