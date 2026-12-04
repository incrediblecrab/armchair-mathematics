```lean
namespace FaceShell

def rankOn {ι : Type*} (V : Finset ι) (x : Cube ι) : ℕ :=
  (V.filter (fun i => x i = true)).card

def faceWeight {ι : Type*} (B : Finset ι) (y x : Cube ι) : ℝ :=
  ∏ i ∈ B, if x i = y i then 1 else 0

noncomputable def mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (B : Finset ι) (y : Cube ι) (V : Finset ι) (k : ℕ) : ℝ :=
  ∑ x : Cube ι, if rankOn V x = k then
    faceWeight B y x * f x * character (Finset.univ \ V) x else 0

noncomputable def occupied {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (B : Finset ι) (y : Cube ι) (V : Finset ι) : Finset ℕ := by
  classical
  exact (Finset.range (V.card + 1)).filter (fun k => mass f B y V k ≠ 0)

private def AffineScore {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) : Prop :=
  ∃ c : ℝ, ∃ w : ι → ℝ, ∀ x, g x = c + ∑ i, w i * sign (x i)

private theorem high_zero {ι : Type*} [Fintype ι] {f : Cube ι → ℝ}
    {s : Finset ι} (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  exact h.not_ge (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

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

private theorem rank_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (t : ℝ) :
    AffineScore (fun x => (rankOn V x : ℝ) - t) := by
  refine ⟨(V.card : ℝ)/2 - t, fun i => if i ∈ V then -(1/2 : ℝ) else 0, ?_⟩
  intro x
  change (rankOn V x : ℝ) - t = (V.card : ℝ)/2 - t +
    ∑ i : ι, (if i ∈ V then -(1/2 : ℝ) else 0) * sign (x i)
  have hc : (rankOn V x : ℝ) = ∑ i ∈ V, if x i = true then (1 : ℝ) else 0 := by
    simp [rankOn, ← Finset.sum_filter]
  have hp (i : ι) : (if x i = true then (1 : ℝ) else 0) =
      1/2 + (-(1/2 : ℝ)) * sign (x i) := by
    cases h : x i <;> norm_num [sign]
  have hu : Finset.univ.filter (fun i : ι => i ∈ V) = V := by ext; simp
  have hw : (∑ i : ι, (if i ∈ V then -(1/2 : ℝ) else 0) * sign (x i)) =
      ∑ i ∈ V, (-(1/2 : ℝ)) * sign (x i) := by
    simp [ite_mul, ← Finset.sum_filter, hu]
  rw [hc, hw]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem char_rank {ι : Type*} [DecidableEq ι] (V : Finset ι) (x : Cube ι) :
    character V x = (-1 : ℝ) ^ rankOn V x := by
  induction V using Finset.induction_on with
  | empty => simp [rankOn, character]
  | @insert i V hi ih =>
    rw [ch_ins hi x, ih]
    cases h : x i <;> simp [rankOn, Finset.filter_insert, h, hi, sign, pow_succ, mul_comm]

private theorem full_character {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ι) (x : Cube ι) :
    character Finset.univ x =
      (-1 : ℝ) ^ rankOn V x * character (Finset.univ \ V) x := by
  rw [← char_rank V x]
  have hd : Disjoint V (Finset.univ \ V) :=
    Finset.disjoint_left.mpr (fun _ hi hb => (Finset.mem_sdiff.mp hb).2 hi)
  have hu : V ∪ (Finset.univ \ V) = Finset.univ := by
    ext i
    by_cases h : i ∈ V <;> simp [h]
  calc
    _ = character (V ∪ (Finset.univ \ V)) x := by rw [hu]
    _ = _ := by simp only [character, Finset.prod_union hd]

private theorem shell_moment {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (B : Finset ι) (y : Cube ι) (V : Finset ι)
    (U : Finset τ) (r : τ → ℝ)
    (h : fourierDegree f + B.card + U.card < Fintype.card ι) :
    (∑ j ∈ Finset.range (V.card + 1),
      (∏ a ∈ U, ((j : ℝ) - r a)) * (-1 : ℝ)^j * mass f B y V j) = 0 := by
  classical
  let F (x : Cube ι) := faceWeight B y x * f x
  let p (k : ℕ) := ∏ a ∈ U, ((k : ℝ) - r a)
  let G (x : Cube ι) := p (rankOn V x) * F x
  have hF : fourierDegree F ≤ fourierDegree f + B.card :=
    degree_mul_many B (fun i x => if x i = y i then (1 : ℝ) else 0) (fixed_affine y) f
  have hG : fourierDegree G ≤ fourierDegree F + U.card :=
    degree_mul_many U (fun a x => (rankOn V x : ℝ) - r a) (fun a => rank_affine V (r a)) F
  have hz := high_zero (f := G) (s := Finset.univ) (by rw [Finset.card_univ]; omega)
  rw [coeffAvg (inferInstance : Fintype (Cube ι)), average] at hz
  calc
    _ = ∑ x, G x * character Finset.univ x := by
      unfold mass
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hr : rankOn V x ∈ Finset.range (V.card + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Finset.card_le_card (Finset.filter_subset _ _)))
      rw [Finset.sum_eq_single (rankOn V x)]
      · rw [if_pos rfl, full_character V x]
        dsimp only [G, p, F]
        ring
      · intro b _ hb
        rw [if_neg (Ne.symm hb), mul_zero]
      · exact fun hn => (hn hr).elim
    _ = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem face_shell_uncertainty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (B : Finset ι) (y : Cube ι) (V : Finset ι)
    (hn : (occupied f B y V).Nonempty) :
    Fintype.card ι + 1 ≤ fourierDegree f + B.card + (occupied f B y V).card := by
  classical
  let K := occupied f B y V
  let I := Finset.range (V.card + 1)
  change Fintype.card ι + 1 ≤ fourierDegree f + B.card + K.card
  obtain ⟨k, hk : k ∈ K⟩ := hn
  have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
  have hkn : mass f B y V k ≠ 0 := (Finset.mem_filter.mp hk).2
  by_contra! hbad
  have he := Finset.card_erase_add_one hk
  have hb : fourierDegree f + B.card + (K.erase k).card < Fintype.card ι := by omega
  let p (j : ℕ) : ℝ := ∏ a ∈ K.erase k, ((j : ℝ) - (a : ℝ))
  have hm : (∑ j ∈ I, p j * (-1 : ℝ)^j * mass f B y V j) = 0 :=
    shell_moment f B y V (K.erase k) (fun a : ℕ => (a : ℝ)) hb
  have off (j : ℕ) (hj : j ∈ I) (hjk : j ≠ k) :
      p j * (-1 : ℝ)^j * mass f B y V j = 0 := by
    by_cases h : mass f B y V j = 0
    · rw [h, mul_zero]
    · have hjK : j ∈ K := Finset.mem_filter.mpr ⟨hj, h⟩
      have h0 : p j = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, hjK⟩) (by simp)
      rw [h0, zero_mul, zero_mul]
  rw [Finset.sum_eq_single k off (fun h => (h hkI).elim)] at hm
  have hp : p k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    apply sub_ne_zero.mpr
    exact_mod_cast (Ne.symm (Finset.mem_erase.mp ha).1)
  exact (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (by norm_num))) hkn) hm

def foot {ι : Type*} [Fintype ι] (z x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ z i)

private theorem second_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (y : Cube ι) (B : Finset ι)
    (hy : f y ≠ 0) (hd : fourierDegree f + B.card < Fintype.card ι) :
    ∃ x, f x ≠ 0 ∧ x ≠ y ∧ ∀ i ∈ B, x i = y i := by
  classical
  by_contra hn
  let F (x : Cube ι) := faceWeight B y x * f x
  have hF : fourierDegree F ≤ fourierDegree f + B.card :=
    degree_mul_many B (fun i x => if x i = y i then (1 : ℝ) else 0) (fixed_affine y) f
  have hz := high_zero (f := F) (s := Finset.univ) (by rwa [Finset.card_univ]; exact hF.trans_lt hd)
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

/-- If the support is stratified into antichains, each successive stratum
can increase the maximum attainable Hamming rank by at most `degree + 1`. -/
theorem rank_cap_on_layers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (z : Cube ι) (layer : Cube ι → ℕ)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → foot z x ⊆ foot z y →
      x ≠ y → layer x < layer y) (y : Cube ι) (hy : f y ≠ 0) :
    (foot z y).card + 1 ≤ (layer y + 1) * (fourierDegree f + 1) := by
  have aux (j : ℕ) : ∀ v, layer v = j → f v ≠ 0 →
      (foot z v).card + 1 ≤ (j + 1) * (fourierDegree f + 1) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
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

end FaceShell
```
