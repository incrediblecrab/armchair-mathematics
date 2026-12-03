import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


private theorem sg_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem char_kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  calc
    _ = ∏ i, (sign (x i) * sign (y i) + 1) := by
      simp [Finset.prod_add, character, ← Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [sg_mul_self, one_add_one_eq_two]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem fourier_expand {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * ∑ s : Finset ι, character s y * character s x := by
      unfold fourierCoeff average
      simp_rw [mul_assoc, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp [char_kernel, Cube, Fintype.card_bool]
      field_simp

private def flipCorner {ι : Type*} [DecidableEq ι] (b : Bool) (u : Finset ι) :
    Cube ι := fun i => if i ∈ u then !b else b

private theorem flip_char {ι : Type*} [DecidableEq ι] (s u : Finset ι) (b : Bool) :
    character s (flipCorner b u) =
      character s (fun _ => b) * (-1 : ℝ) ^ (s ∩ u).card := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert a s ha ih =>
    by_cases h : a ∈ u
    · have hnot : a ∉ s ∩ u := by simp [ha]
      rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem hnot, pow_succ]
      simp only [character, Finset.prod_insert ha] at ih ⊢
      rw [ih]
      cases b <;> simp [flipCorner, h, sign]
    · rw [Finset.insert_inter_of_notMem h]
      simp only [character, Finset.prod_insert ha] at ih ⊢
      rw [ih]
      simp [flipCorner, h, mul_assoc]

private def w7 : ℕ → ℤ
  | 0 => 36
  | 1 => -15
  | 2 => 4
  | 5 => -1
  | 7 => 6
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem w7_cert : ∀ t : Finset (Fin 7), t.card ≤ 3 →
    (∑ u : Finset (Fin 7), w7 u.card * (-1 : ℤ) ^ (t ∩ u).card) = 0 := by
  decide +kernel

private def lo7 (k : ℕ) : ℤ :=
  if k = 0 then 36 else if k = 1 then 15 else -|w7 k|

set_option maxRecDepth 20000 in
private theorem lo7_sum : (∑ u : Finset (Fin 7), lo7 u.card) = 30 := by
  decide +kernel

private theorem seven_char {ι : Type*} [DecidableEq ι] (e : Fin 7 ↪ ι)
    (b : Bool) (s : Finset ι) (hs : s.card ≤ 3) :
    (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
      character s (flipCorner b (u.map e))) = 0 := by
  let t := Finset.univ.filter (fun j : Fin 7 => e j ∈ s)
  have ht : t.card ≤ s.card := by
    rw [← Finset.card_map (f := e) (s := t)]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  have inter_map (u : Finset (Fin 7)) : s ∩ u.map e = (t ∩ u).map e := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_map, t, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, j, hj, rfl⟩
      exact ⟨j, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨j, ⟨hi, hj⟩, rfl⟩
      exact ⟨hi, j, hj, rfl⟩
  have he : (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
      (-1 : ℝ) ^ (t ∩ u).card) = 0 := by
    exact_mod_cast w7_cert t (ht.trans hs)
  simp_rw [flip_char, inter_map, Finset.card_map]
  calc
    _ = (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
        (-1 : ℝ) ^ (t ∩ u).card) * character s (fun _ => b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by rw [he, zero_mul]

private theorem seven_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 7 ↪ ι) (b : Bool) (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 3) :
    (∑ u : Finset (Fin 7), (w7 u.card : ℝ) * f (flipCorner b (u.map e))) = 0 := by
  classical
  calc
    _ = ∑ u : Finset (Fin 7), (w7 u.card : ℝ) * ∑ s : Finset ι,
        fourierCoeff f s * character s (flipCorner b (u.map e)) := by
      simp_rw [fourier_expand]
    _ = ∑ s : Finset ι, fourierCoeff f s * ∑ u : Finset (Fin 7),
        (w7 u.card : ℝ) * character s (flipCorner b (u.map e)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : fourierCoeff f s = 0
      · simp [h]
      · have hs : s.card ≤ fourierDegree f := by
          unfold fourierDegree
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [seven_char e b s (hs.trans hd), mul_zero]

private noncomputable def sens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (b : Bool) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => f (flipCorner b {i}) ≠ f (fun _ => b))

private theorem sens_le_six {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 3) (b : Bool) :
    (sens f b).card ≤ 6 := by
  classical
  by_contra! h
  obtain ⟨t, hsub, ht⟩ := Finset.exists_subset_card_eq (s := sens f b) (n := 7) h
  let v := t.equivFinOfCardEq ht
  let e : Fin 7 ↪ ι := v.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let c : Cube ι := fun _ => b
  have he (j : Fin 7) : f (flipCorner b {e j}) ≠ f c := by
    have hm : e j ∈ sens f b := hsub (v.symm j).property
    exact (Finset.mem_filter.mp hm).2
  have lower (u : Finset (Fin 7)) :
      (lo7 u.card : ℝ) ≤ f c * ((w7 u.card : ℝ) * f (flipCorner b (u.map e))) := by
    by_cases h0 : u.card = 0
    · obtain rfl := Finset.card_eq_zero.mp h0
      have hz : flipCorner b ((∅ : Finset (Fin 7)).map e) = c := by
        ext i
        simp [flipCorner, c]
      rw [hz]
      rcases hb c with hc | hc <;> norm_num [hc, lo7, w7]
    by_cases h1 : u.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      have hn := he j
      have hv : f (flipCorner b {e j}) = -f c := by
        rcases hb c with hc | hc <;> rcases hb (flipCorner b {e j}) with hx | hx
        · exact (hn (hx.trans hc.symm)).elim
        · norm_num [hc, hx]
        · norm_num [hc, hx]
        · exact (hn (hx.trans hc.symm)).elim
      simp only [Finset.map_singleton, Finset.card_singleton, hv]
      rcases hb c with hc | hc <;> norm_num [hc, lo7, w7]
    have hn := neg_abs_le (w7 u.card : ℝ)
    have hp := neg_le_neg (le_abs_self (w7 u.card : ℝ))
    simp only [lo7, if_neg h0, if_neg h1, Int.cast_neg, Int.cast_abs]
    rcases hb c with hc | hc <;> rcases hb (flipCorner b (u.map e)) with hx | hx <;>
      simp only [hc, hx, neg_one_mul, mul_neg_one, one_mul, mul_one, neg_neg] <;> assumption
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => lower u)
  rw [← Finset.mul_sum, seven_vanish e b f hd, mul_zero] at hsum
  have hlo : (∑ u : Finset (Fin 7), (lo7 u.card : ℝ)) = 30 := by
    exact_mod_cast lo7_sum
  linarith

private noncomputable def cornerD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (b : Bool) : ℝ :=
  ∑ i, (f (fun _ => b) - f (flipCorner b {i})) / 2

private theorem cornerD_bool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (b : Bool) :
    cornerD f b = f (fun _ => b) * (sens f b).card := by
  classical
  unfold cornerD
  calc
    _ = ∑ i : ι, f (fun _ => b) *
        (if f (flipCorner b {i}) ≠ f (fun _ => b) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hb (fun _ => b) with hc | hc <;> rcases hb (flipCorner b {i}) with hx | hx <;>
        norm_num [hc, hx]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_boole]; rfl

private theorem char_flip_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι)
    (b : Bool) :
    (character s (fun _ => b) - character s (flipCorner b {i})) / 2 =
      if i ∈ s then character s (fun _ => b) else 0 := by
  rw [flip_char]
  by_cases hi : i ∈ s
  · have he : s ∩ {i} = {i} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
    simp [hi, he]
  · have he : s ∩ {i} = ∅ := by
      ext a
      by_cases ha : a = i <;> simp_all
    simp [hi, he]

private theorem cornerD_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (b : Bool) :
    cornerD f b = ∑ s : Finset ι,
      fourierCoeff f s * ((s.card : ℝ) * character s (fun _ => b)) := by
  classical
  unfold cornerD
  calc
    _ = ∑ i, ∑ s : Finset ι, fourierCoeff f s *
        ((character s (fun _ => b) - character s (flipCorner b {i})) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← fourier_expand f (fun _ => b), ← fourier_expand f (flipCorner b {i}),
        ← Finset.sum_sub_distrib]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp_rw [char_flip_one]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, Finset.sum_ite_mem]
      simp

private theorem corner_expr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (b : Bool) :
    3 * f (fun _ => b) - cornerD f b =
      ∑ s : Finset ι, (3 - (s.card : ℝ)) * fourierCoeff f s * (sign b) ^ s.card := by
  classical
  rw [← fourier_expand f (fun _ => b), cornerD_fourier, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp [character]
  ring

private theorem single_as {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) :
    (∑ s : Finset ι, if s.card = 1 then fourierCoeff f s else 0) = singletonSum f := by
  classical
  calc
    _ = ∑ s : Finset ι, ∑ i : ι, if {i} = s then fourierCoeff f {i} else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp
      · have hn (i : ι) : {i} ≠ s := by
          intro hi
          simp [← hi] at h
        simp [h, hn]
    _ = _ := by rw [Finset.sum_comm]; simp [singletonSum]

private theorem corner_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 3) :
    (3 * f (fun _ => false) - cornerD f false) -
      (3 * f (fun _ => true) - cornerD f true) = 4 * singletonSum f := by
  classical
  rw [corner_expr, corner_expr, ← Finset.sum_sub_distrib, ← single_as f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases ha : fourierCoeff f s = 0
  · simp [ha]
  · have hs : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    have h3 := hs.trans hd
    interval_cases h : s.card <;> norm_num [h, sign] <;> ring

theorem cubic_singleton_bound {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 3) :
    |singletonSum f| ≤ 3 / 2 := by
  classical
  have bd (b : Bool) :
      -3 ≤ 3 * f (fun _ => b) - cornerD f b ∧
        3 * f (fun _ => b) - cornerD f b ≤ 3 := by
    rw [cornerD_bool f hb b]
    have hn : ((sens f b).card : ℝ) ≤ 6 := by exact_mod_cast sens_le_six f hb hd b
    have hz : (0 : ℝ) ≤ (sens f b).card := by positivity
    rcases hb (fun _ => b) with hc | hc <;> rw [hc] <;> constructor <;> linarith
  rw [abs_le]
  constructor <;>
    linarith [(bd false).1, (bd false).2, (bd true).1, (bd true).2, corner_identity f hd]

theorem partial_singleton_bound {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (hb : IsBoolean f) (s : Finset ι) :
    ∑ i ∈ s, fourierCoeff f {i} ≤ average (fun x : Cube ι => |∑ i ∈ s, sign (x i)|) := by
  classical
  unfold fourierCoeff average
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  simp only [character, Finset.prod_singleton, ← Finset.mul_sum]
  rcases hb x with he | he
  · simpa only [he, neg_one_mul] using (neg_le_abs (∑ i ∈ s, sign (x i)))
  · simpa only [he, one_mul] using (le_abs_self (∑ i ∈ s, sign (x i)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ten_abs_exact :
    (∑ x : Cube (Fin 10), |∑ i, (if x i then (-1 : ℤ) else 1)|) = 2520 := by
  decide +kernel

theorem ten_cube_abs :
    average (fun x : Cube (Fin 10) => |∑ i, sign (x i)|) = 315 / 128 := by
  have hsign (b : Bool) : sign b = ((if b then (-1 : ℤ) else 1) : ℝ) := by
    cases b <;> norm_num [sign]
  unfold average
  simp_rw [hsign, ← Int.cast_sum, ← Int.cast_abs, ← Int.cast_sum]
  rw [ten_abs_exact]
  norm_num [Cube, Fintype.card_bool]

theorem quartic_coordinate_extraction
    (a b c u v w : ℝ)
    (h0 : a + b + c = u)
    (h1 : 2*b + 4*c = (14*u - (v - (1-u))) / 2)
    (h2 : 2*b + 12*c = (14*13*u - 26*(v-(1-u)) + 2*(w-(4-v))) / 4) :
    16*a = 29*u - 7*v + w + 4 := by
  linarith

#check Equiv.sumCompl
#check Equiv.sumPiEquivProdPi
#check Fintype.sum_equiv
#check Equiv.piCongrLeft
#check Finset.univ_map_equiv_toEmbedding
#check Fintype.sum_prod_type



end Problem
