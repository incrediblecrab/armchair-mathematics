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


noncomputable def gateMean {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ := by
  classical
  exact average f

theorem gate_coeff_mean {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = gateMean (fun x => f x * character s x) := rfl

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
  simp only [character, gateNeg, gate_sign_not, Finset.prod_mul_distrib, Finset.prod_const]

theorem gate_mean_scale {ι : Type*} [Fintype ι] (c : ℝ) (F : Cube ι → ℝ) :
    gateMean (fun x => c * F x) = c * gateMean F := by
  simp only [gateMean, average, ← Finset.mul_sum]
  ring

theorem gate_mean_neg {ι : Type*} [Fintype ι] (F : Cube ι → ℝ) :
    gateMean (fun x => -F x) = -gateMean F := by simp [gateMean, average]

theorem gate_reflect {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (fun x => f (gateNeg x)) t = (-1 : ℝ)^t.card * fourierCoeff f t := by
  classical
  let e : Cube ι ≃ Cube ι := ⟨gateNeg, gateNeg, gateNeg_neg, gateNeg_neg⟩
  calc
    _ = gateMean (fun y => f y * character t (gateNeg y)) := by
        unfold fourierCoeff gateMean average
        congr 1
        simpa only [e, Equiv.coe_fn_mk, gateNeg_neg] using
          e.sum_comp (fun y => f y * character t (gateNeg y))
    _ = gateMean (fun y => (-1 : ℝ)^t.card * (f y * character t y)) := by
        simp_rw [gate_neg_char, mul_left_comm (f _)]
    _ = _ := gate_mean_scale _ _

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
  have hz : gateNeg x 0 = !(x 0) := rfl
  unfold gateLift
  rw [ht, hz]
  cases b <;> cases h : x 0 <;> simp [h]

theorem gate_avg_cons {n : ℕ} (F : Cube (Fin (n+1)) → ℝ) :
    gateMean F = (gateMean (fun y => F (Fin.cons false y)) +
      gateMean (fun y => F (Fin.cons true y))) / 2 := by
  classical
  let e : (Bool × Cube (Fin n)) ≃ Cube (Fin (n+1)) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := by rintro ⟨a,y⟩; simp
      right_inv := by intro x; simp }
  suffices H : ∀ (A : Fintype (Cube (Fin (n+1)))) (B : Fintype (Cube (Fin n))),
      @average _ A F = (@average _ B (fun y => F (Fin.cons false y)) +
      @average _ B (fun y => F (Fin.cons true y))) / 2 by apply H
  intro A B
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
  rw [← gate_reflect, gate_coeff_mean, gate_avg_cons]
  cases b <;>
    simp [gateLift, gate_char_map, neg_mul, gate_mean_neg, gate_coeff_mean,
      sub_eq_add_neg, add_comm]

theorem gate_lift_insert {n : ℕ} (b : Bool) (f : Cube (Fin n) → ℝ) (t : Finset (Fin n)) :
    fourierCoeff (gateLift b f) (insert 0 (t.map (Fin.succEmb n))) =
      sign b * (fourierCoeff f t + (-1 : ℝ)^t.card * fourierCoeff f t) / 2 := by
  rw [← gate_reflect, gate_coeff_mean, gate_avg_cons]
  cases b <;>
    simp [gateLift, gate_char_insert, sign, neg_mul, mul_neg, gate_mean_neg,
      gate_coeff_mean, add_comm] <;> ring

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
  have hz : fourierCoeff (gateLift b f) {0} =
      sign b * (fourierCoeff f ∅ + fourierCoeff f ∅) / 2 := by
    simpa using gate_lift_insert b f ∅
  have hj (i : Fin n) : fourierCoeff (gateLift b f) {i.succ} = fourierCoeff f {i} := by
    have h := gate_lift_map b f {i}
    simp only [Finset.map_singleton, Finset.card_singleton, pow_one, neg_one_mul] at h
    change fourierCoeff (gateLift b f) {i.succ} = _ at h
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

theorem gate_sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem gate_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ∏ i ∈ s, (sign (x i) * sign (y i)) := by
            simp [character, Finset.prod_mul_distrib]
    _ = ∏ i : ι, (sign (x i) * sign (y i) + 1) := by
          rw [Finset.prod_add_one]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [gate_sign_sq, Cube, Fintype.card_pi] <;> norm_num
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem gate_expand {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
          simp only [fourierCoeff, average, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * (if y = x then (Fintype.card (Cube ι) : ℝ) else 0) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, gate_kernel]
    _ = _ := by simp [mul_ite, hc, mul_left_comm]

theorem gate_tensor {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → Cube κ → ℝ) :
    gateMean (fun z : Cube (ι × κ) => ∏ i, h i (fun j => z (i,j))) =
      ∏ i, gateMean (h i) := by
  classical
  let e : (ι → Cube κ) ≃ Cube (ι × κ) := (Equiv.curry ι κ Bool).symm
  unfold gateMean average
  rw [← Fintype.card_congr e, ← e.sum_comp _, Fintype.card_fun, Nat.cast_pow]
  simp only [e, Equiv.curry_symm_apply]
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib]
  simp

noncomputable def gateFiber {ι κ : Type*} [Fintype κ] (s : Finset (ι × κ)) (i : ι) : Finset κ := by
  classical
  exact Finset.univ.filter (fun j => (i,j) ∈ s)

def gatePairEmb {ι κ : Type*} (i : ι) : κ ↪ ι × κ :=
  ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩

theorem gate_fiber_map {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (s : Finset (ι × κ)) (i : ι) :
    (gateFiber s i).map (gatePairEmb i) = s.filter (fun p => p.1 = i) := by
  classical
  ext ⟨a,b⟩
  by_cases h : a = i
  · subst a
    simp [gateFiber, gatePairEmb, Finset.mem_map]
  · simp [gateFiber, gatePairEmb, Finset.mem_map, h, Ne.symm h]

theorem gate_fiber_char {ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset (ι × κ))
    (z : Cube (ι × κ)) :
    character s z = ∏ i, character (gateFiber s i) (fun j => z (i,j)) := by
  classical
  have h := Finset.prod_fiberwise s Prod.fst (fun p => sign (z p))
  rw [← h]
  apply Finset.prod_congr rfl
  intro i _
  rw [← gate_fiber_map, Finset.prod_map]
  rfl

theorem gate_fiber_card {ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset (ι × κ)) :
    s.card = ∑ i, (gateFiber s i).card := by
  classical
  have h := Finset.sum_fiberwise s Prod.fst (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, ← gate_fiber_map, Finset.card_map] using h.symm

#check Equiv.curry_symm_apply
#check Finset.prod_ite_mem
#check Finset.prod_ite_mem_eq
#check Finset.prod_filter
#check Finset.prod_eq_zero_iff
#check Finset.sum_eq_single
#check Equiv.finsetCongr
#check exists_pow_gt_of_one_lt



end Problem
