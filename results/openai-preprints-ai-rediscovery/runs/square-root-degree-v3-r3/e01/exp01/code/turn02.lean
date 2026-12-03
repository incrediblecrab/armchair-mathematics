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


theorem gate_card_le {ι : Type*} [Fintype ι] {f : Cube ι → ℝ} {s : Finset ι}
    (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

def gateNeg {ι : Type*} (x : Cube ι) : Cube ι := fun i => !(x i)

@[simp] theorem gateNeg_neg {ι : Type*} (x : Cube ι) : gateNeg (gateNeg x) = x := by
  funext i
  simp [gateNeg]

def GateOdd {ι : Type*} (f : Cube ι → ℝ) : Prop := ∀ x, f (gateNeg x) = -f x

theorem gate_sign_not (b : Bool) : sign (!b) = (-1) * sign b := by
  cases b <;> norm_num [sign]

theorem gate_neg_char {ι : Type*} (s : Finset ι) (x : Cube ι) :
    character s (gateNeg x) = (-1 : ℝ)^s.card * character s x := by
  simp [character, gateNeg, gate_sign_not, Finset.prod_mul_distrib]

theorem gate_avg_scale {α : Type*} [Fintype α] (c : ℝ) (F : α → ℝ) :
    average (fun x => c * F x) = c * average F := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem gate_avg_neg {α : Type*} [Fintype α] (F : α → ℝ) :
    average (fun x => -F x) = -average F := by simp [average]

theorem gate_reflect {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (fun x => f (gateNeg x)) t = (-1 : ℝ)^t.card * fourierCoeff f t := by
  classical
  let e : Cube ι ≃ Cube ι := ⟨gateNeg, gateNeg, gateNeg_neg, gateNeg_neg⟩
  calc
    _ = average (fun y => f y * character t (gateNeg y)) := by
        unfold fourierCoeff average
        congr 1
        simpa only [e, Equiv.coe_fn_mk, gateNeg_neg] using
          e.sum_comp (fun y => f y * character t (gateNeg y))
    _ = average (fun y => (-1 : ℝ)^t.card * (f y * character t y)) := by
        simp_rw [gate_neg_char, mul_left_comm (f _)]
    _ = _ := gate_avg_scale _ _

noncomputable def gateLift {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ)
    (x : Cube (Fin (n+1))) : ℝ :=
  if x 0 = b then f (Fin.tail x) else -f (gateNeg (Fin.tail x))

theorem gate_lift_bool {n : ℕ} (b : Bool) {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) :
    IsBoolean (gateLift b f) := by
  intro x
  unfold gateLift
  split_ifs
  · exact hf _
  · rcases hf (gateNeg (Fin.tail x)) with h | h <;> simp [h]

theorem gate_lift_odd {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) :
    GateOdd (gateLift b f) := by
  intro x
  have ht : Fin.tail (gateNeg x) = gateNeg (Fin.tail x) := rfl
  unfold gateLift
  rw [ht]
  change (if !(x 0) = b then _ else _) = _
  cases b <;> cases h : x 0 <;> simp [h]

theorem gate_avg_cons {n : ℕ} (F : Cube (Fin (n+1)) → ℝ) :
    average F = (average (fun y => F (Fin.cons false y)) +
      average (fun y => F (Fin.cons true y))) / 2 := by
  classical
  let e : (Bool × Cube (Fin n)) ≃ Cube (Fin (n+1)) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := by rintro ⟨a,y⟩; simp
      right_inv := by intro x; simp }
  unfold average
  rw [← Fintype.card_congr e, ← e.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    Fintype.sum_bool, e, Equiv.coe_fn_mk, mul_inv_rev]
  ring

theorem gate_zero_not_map {n : ℕ} (t : Finset (Fin n)) :
    0 ∉ t.map (Fin.succEmb n) := by simp [Finset.mem_map]

theorem gate_char_map {n : ℕ} (t : Finset (Fin n)) (a : Bool) (x : Cube (Fin n)) :
    character (t.map (Fin.succEmb n)) (Fin.cons a x) = character t x := by
  simp [character, Finset.prod_map]

theorem gate_char_insert {n : ℕ} (t : Finset (Fin n)) (a : Bool) (x : Cube (Fin n)) :
    character (insert 0 (t.map (Fin.succEmb n))) (Fin.cons a x) = sign a * character t x := by
  simp [character, Finset.prod_insert (gate_zero_not_map t), Finset.prod_map]

theorem gate_lift_map {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) (t : Finset (Fin n)) :
    fourierCoeff (gateLift b f) (t.map (Fin.succEmb n)) =
      (fourierCoeff f t - (-1 : ℝ)^t.card * fourierCoeff f t) / 2 := by
  change average _ = _
  rw [gate_avg_cons, ← gate_reflect]
  unfold fourierCoeff
  cases b <;>
    simp [gateLift, gate_char_map, neg_mul, gate_avg_neg, sub_eq_add_neg, add_comm]

theorem gate_lift_insert {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) (t : Finset (Fin n)) :
    fourierCoeff (gateLift b f) (insert 0 (t.map (Fin.succEmb n))) =
      sign b * (fourierCoeff f t + (-1 : ℝ)^t.card * fourierCoeff f t) / 2 := by
  change average _ = _
  rw [gate_avg_cons, ← gate_reflect]
  unfold fourierCoeff
  cases b <;>
    simp [gateLift, gate_char_insert, sign, neg_mul, gate_avg_neg, add_comm, neg_add_rev]

theorem gate_split_set {n : ℕ} (s : Finset (Fin (n+1))) :
    ∃ t : Finset (Fin n), s = t.map (Fin.succEmb n) ∨ s = insert 0 (t.map (Fin.succEmb n)) := by
  classical
  let t := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  refine ⟨t, ?_⟩
  by_cases h : 0 ∈ s
  · right
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [t, h, Finset.mem_map]
  · left
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [t, h, Finset.mem_map]

theorem gate_lift_degree {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) :
    fourierDegree (gateLift b f) ≤ fourierDegree f + 1 := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  obtain ⟨t, rfl | rfl⟩ := gate_split_set s
  · rw [gate_lift_map] at hn
    have ht : fourierCoeff f t ≠ 0 := by intro h; simp [h] at hn
    simp only [Finset.card_map]
    exact (gate_card_le ht).trans (Nat.le_succ _)
  · rw [gate_lift_insert] at hn
    have ht : fourierCoeff f t ≠ 0 := by intro h; simp [h] at hn
    simpa [Finset.card_insert_of_notMem (gate_zero_not_map t)] using Nat.succ_le_succ (gate_card_le ht)

theorem gate_lift_sum {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) :
    singletonSum (gateLift b f) = singletonSum f + sign b * fourierCoeff f ∅ := by
  have hz := gate_lift_insert b f ∅
  simp only [Finset.map_empty, Finset.insert_empty_eq, Finset.card_empty, pow_zero, one_mul] at hz
  have hj (i : Fin n) : fourierCoeff (gateLift b f) {i.succ} = fourierCoeff f {i} := by
    have h := gate_lift_map b f {i}
    simp only [Finset.map_singleton, Fin.succEmb_apply, Finset.card_singleton, pow_one, neg_one_mul] at h
    linarith
  unfold singletonSum
  rw [Fin.sum_univ_succ, hz]
  simp_rw [hj]
  ring

theorem gate_no_seed_implies_P
    (H : ∀ n : ℕ, ∀ g : Cube (Fin n) → ℝ, IsBoolean g → GateOdd g →
      singletonSum g ≤ Real.sqrt (fourierDegree g)) : P := by
  refine ⟨Real.sqrt 2, ?_⟩
  intro n f hf
  by_cases hd : fourierDegree f = 0
  · have hc (i : Fin n) : fourierCoeff f {i} = 0 := by
      by_contra hn
      simpa [hd] using gate_card_le hn
    simp [singletonSum, hc, hd]
  · let b := decide (fourierCoeff f ∅ < 0)
    have hpos : 0 ≤ sign b * fourierCoeff f ∅ := by
      by_cases h : fourierCoeff f ∅ < 0 <;> simp [b, h, sign] <;> linarith
    have h := H _ _ (gate_lift_bool b hf) (gate_lift_odd b f)
    rw [gate_lift_sum] at h
    have hdeg : fourierDegree (gateLift b f) ≤ 2 * fourierDegree f := by
      have := gate_lift_degree b f
      omega
    calc
      _ ≤ Real.sqrt (fourierDegree (gateLift b f)) := by linarith
      _ ≤ Real.sqrt (2 * (fourierDegree f : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hdeg)
      _ = _ := Real.sqrt_mul (by norm_num) _

#check Fintype.sum_prod_type
#check Equiv.curry
#check Equiv.arrowCongr
#check Finset.card_biUnion_le
#check Finset.sum_bij



end Problem
