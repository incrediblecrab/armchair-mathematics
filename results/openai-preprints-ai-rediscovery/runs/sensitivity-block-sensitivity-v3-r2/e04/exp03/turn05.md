```lean
noncomputable def swLayer (R : Type) [Fintype R] (h : ℕ) : Finset (Finset R) :=
  Finset.univ.powersetCard h

noncomputable def swUp {R : Type} [Fintype R] (S : Finset R) : Finset (Finset R) :=
  Sᶜ.image (fun r => insert r S)

noncomputable def swDown {R : Type} (T : Finset R) : Finset (Finset R) :=
  T.image (fun r => T.erase r)

theorem sw_mem_layer {R : Type} [Fintype R] {h : ℕ} {S : Finset R} :
    S ∈ swLayer R h ↔ S.card = h := by simp [swLayer]

theorem sw_incidence {R : Type} [Fintype R] {S T : Finset R} :
    T ∈ swUp S ↔ S ∈ swDown T := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_insert_self _ _,
      Finset.erase_insert (Finset.mem_compl.mp hr)⟩
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_compl.mpr (by simp),
      Finset.insert_erase hr⟩

theorem sw_up_step {R : Type} [Fintype R] {S T : Finset R} (ht : T ∈ swUp S) :
    T.card = S.card + 1 := by
  classical
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)

theorem sw_up_card {R : Type} [Fintype R] (S : Finset R) :
    (swUp S).card = Fintype.card R - S.card := by
  classical
  unfold swUp
  rw [Finset.card_image_of_injOn, Finset.card_compl]
  intro i hi j _ he
  change insert i S = insert j S at he
  have hm : i ∈ insert j S := by rw [← he]; exact Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hm).resolve_right (Finset.mem_compl.mp hi)

theorem sw_down_card {R : Type} (T : Finset R) : (swDown T).card = T.card := by
  classical
  unfold swDown
  apply Finset.card_image_of_injOn
  intro i hi j _ he
  change T.erase i = T.erase j at he
  by_contra hn
  have hm : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hn, hi⟩
  rw [← he] at hm
  simpa using hm

theorem sw_transport {R M : Type} [Fintype R] [AddCommMonoid M]
    (h : ℕ) (v : Finset R → Finset R → M) :
    (∑ S ∈ swLayer R h, ∑ T ∈ swUp S, v S T) =
      ∑ T ∈ swLayer R (h+1), ∑ S ∈ swDown T, v S T := by
  classical
  apply Finset.sum_comm'
  intro S T
  simp only [sw_mem_layer]
  constructor
  · rintro ⟨hS, ht⟩
    exact ⟨sw_incidence.mp ht, by rw [sw_up_step ht, hS]⟩
  · rintro ⟨hs, hT⟩
    have ht := sw_incidence.mpr hs
    have he := sw_up_step ht
    exact ⟨by omega, ht⟩

theorem sw_left {R : Type} [Fintype R] (h : ℕ) (q : Finset R → ℝ) :
    (∑ S ∈ swLayer R h, ∑ _T ∈ swUp S, q S) =
      (∑ S ∈ swLayer R h, q S) * ↑(Fintype.card R - h) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hs
  rw [Finset.sum_const, nsmul_eq_mul, sw_up_card, sw_mem_layer.mp hs, mul_comm]

theorem sw_right {R : Type} [Fintype R] (h : ℕ) (q : Finset R → ℝ) :
    (∑ S ∈ swLayer R h, ∑ T ∈ swUp S, q T) =
      (∑ T ∈ swLayer R (h+1), q T) * ↑(h+1 : ℕ) := by
  classical
  rw [sw_transport, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T ht
  rw [Finset.sum_const, nsmul_eq_mul, sw_down_card, sw_mem_layer.mp ht, mul_comm]

def swTag (a : Bool) : ℝ := if a then 1 else 0

def swJump (a b : Bool) : ℝ := if a ≠ b then 1 else 0

theorem sw_jump_abs (a b : Bool) : |swTag b - swTag a| = swJump a b := by
  cases a <;> cases b <;> norm_num [swTag, swJump]

noncomputable def swProb {R : Type} [Fintype R] (a : Finset R → Bool) (h : ℕ) : ℝ :=
  (∑ S ∈ swLayer R h, swTag (a S)) / (swLayer R h).card

theorem sw_layer_pos {R : Type} [Fintype R] {h : ℕ} (hh : h ≤ Fintype.card R) :
    (0 : ℝ) < (swLayer R h).card := by
  rw [swLayer, Finset.card_powersetCard, Finset.card_univ]
  exact_mod_cast Nat.choose_pos hh

theorem sw_prob_mul {R : Type} [Fintype R] (a : Finset R → Bool) {h : ℕ}
    (hh : h ≤ Fintype.card R) :
    swProb a h * (swLayer R h).card = ∑ S ∈ swLayer R h, swTag (a S) :=
  div_mul_cancel₀ _ (ne_of_gt (sw_layer_pos hh))

theorem sw_density_step {R : Type} [Fintype R] (a : Finset R → Bool) (h k : ℕ)
    (hh : h < Fintype.card R)
    (hu : ∀ S ∈ swLayer R h, (∑ T ∈ swUp S, swJump (a S) (a T)) ≤ k)
    (hd : ∀ T ∈ swLayer R (h+1), (∑ S ∈ swDown T, swJump (a S) (a T)) ≤ k) :
    |swProb a (h+1) - swProb a h| * ↑(max (Fintype.card R - h) (h+1)) ≤ k := by
  classical
  let L : ℝ := (swLayer R h).card
  let U : ℝ := (swLayer R (h+1)).card
  let l : ℝ := Fintype.card R - h
  let u : ℝ := (h+1 : ℕ)
  have hl : (↑(Fintype.card R - h) : ℝ) = l := Nat.cast_sub hh.le
  have hL : 0 < L := sw_layer_pos hh.le
  have hU : 0 < U := sw_layer_pos hh
  have hmass : L*l = U*u := by
    have he := (sw_left (R := R) h (fun _ => (1:ℝ))).symm.trans
      (sw_right (R := R) h (fun _ => (1:ℝ)))
    simpa [L,U,u,hl] using he
  have hleft : swProb a h * (L*l) = (∑ S ∈ swLayer R h, swTag (a S)) * l := by
    rw [← mul_assoc, sw_prob_mul a hh.le]
  have hright : swProb a (h+1) * (L*l) =
      (∑ T ∈ swLayer R (h+1), swTag (a T)) * u := by
    rw [hmass, ← mul_assoc, sw_prob_mul a hh]
  let delta := |swProb a (h+1) - swProb a h|
  let J := ∑ S ∈ swLayer R h, ∑ T ∈ swUp S, swJump (a S) (a T)
  have hflux : (∑ S ∈ swLayer R h, ∑ T ∈ swUp S, (swTag (a T) - swTag (a S))) =
      (swProb a (h+1) - swProb a h) * (L*l) := by
    simp only [Finset.sum_sub_distrib]
    rw [sw_right, sw_left, sub_mul, hleft, hright, hl]
  have htri : delta * (L*l) ≤ J := by
    have hl0 : 0 ≤ l := hl ▸ Nat.cast_nonneg _
    calc
      _ = |∑ S ∈ swLayer R h, ∑ T ∈ swUp S, (swTag (a T) - swTag (a S))| := by
        rw [hflux, abs_mul, abs_of_nonneg (mul_nonneg hL.le hl0)]
      _ ≤ ∑ S ∈ swLayer R h, |∑ T ∈ swUp S, (swTag (a T) - swTag (a S))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ J := by
        apply Finset.sum_le_sum
        intro S _
        simpa only [sw_jump_abs] using
          Finset.abs_sum_le_sum_abs (fun T => swTag (a T) - swTag (a S)) (swUp S)
  have hJu : J ≤ L*k := (Finset.sum_le_sum hu).trans_eq (by simp [L])
  have hJd : J ≤ U*k := by
    unfold J
    rw [sw_transport]
    exact (Finset.sum_le_sum hd).trans_eq (by simp [U])
  have h1 : delta * l ≤ k := by
    apply (mul_le_mul_iff_right₀ hL).mp
    calc
      _ = delta * (L*l) := by ring
      _ ≤ L*k := htri.trans hJu
  have h2 : delta * u ≤ k := by
    apply (mul_le_mul_iff_right₀ hU).mp
    calc
      _ = delta * (U*u) := by ring
      _ = delta * (L*l) := by rw [hmass]
      _ ≤ U*k := htri.trans hJd
  rcases le_total (Fintype.card R - h) (h+1) with hb | hb
  · simpa only [max_eq_right hb] using h2
  · simpa only [max_eq_left hb, hl] using h1

#check mul_le_mul_iff_right₀
#check mul_le_mul_iff_left₀
```
