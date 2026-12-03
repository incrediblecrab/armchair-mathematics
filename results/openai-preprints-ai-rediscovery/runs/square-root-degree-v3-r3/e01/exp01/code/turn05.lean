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

theorem gate_mean_sum {ι α : Type*} [Fintype ι] [Fintype α] (h : α → Cube ι → ℝ) :
    gateMean (fun x => ∑ a, h a x) = ∑ a, gateMean (h a) := by
  unfold gateMean average
  rw [Finset.sum_comm, Finset.mul_sum]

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

theorem gate_odd_balanced {ι : Type*} [Fintype ι] {g : Cube ι → ℝ} (ho : GateOdd g) :
    fourierCoeff g ∅ = 0 := by
  have h := gate_reflect g ∅
  have he : (fun x => g (gateNeg x)) = (fun x => -g x) := funext ho
  rw [he] at h
  simp [gate_coeff_mean, character, gate_mean_neg] at h ⊢ <;> linarith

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
  cases b <;> cases h : x 0 <;> simp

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
      gate_coeff_mean, add_comm]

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

theorem gate_zero_sum {ι : Type*} [Fintype ι] {f : Cube ι → ℝ} (hd : fourierDegree f = 0) :
    singletonSum f = 0 := by
  have hc (i : ι) : fourierCoeff f {i} = 0 := by
    by_contra hn
    simpa [hd] using gate_card_le hn
  simp [singletonSum, hc]

theorem gate_no_seed_implies_P
    (H : ∀ n : ℕ, ∀ g : Cube (Fin n) → ℝ, IsBoolean g → GateOdd g →
      singletonSum g ≤ Real.sqrt (fourierDegree g)) : P := by
  refine ⟨Real.sqrt 2, ?_⟩
  intro n f hf
  by_cases hd : fourierDegree f = 0
  · simp [gate_zero_sum hd, hd]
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
    _ = ∏ i : ι, (sign (x i) * sign (y i) + 1) := by rw [Finset.prod_add_one]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [gate_sign_sq, Cube, Fintype.card_pi]; norm_num
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem gate_expand {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
          simp only [fourierCoeff, average, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * (if y = x then (Fintype.card (Cube ι) : ℝ) else 0) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, gate_kernel]
    _ = _ := by simp [mul_ite, mul_left_comm]

theorem gate_tensor {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → Cube κ → ℝ) :
    gateMean (fun z : Cube (ι × κ) => ∏ i, h i (fun j => z (i,j))) =
      ∏ i, gateMean (h i) := by
  classical
  let e : (ι → Cube κ) ≃ Cube (ι × κ) := (Equiv.curry ι κ Bool).symm
  suffices H : ∀ (A : Fintype (Cube (ι × κ))) (B : Fintype (Cube κ)),
      @average _ A (fun z => ∏ i, h i (fun j => z (i,j))) = ∏ i, @average _ B (h i) by
    apply H
  intro A B
  unfold average
  rw [← Fintype.card_congr e, ← e.sum_comp _, Fintype.card_fun, Nat.cast_pow]
  simp only [e, Equiv.curry_symm_apply, Function.uncurry]
  rw [← Fintype.prod_sum h, Finset.prod_mul_distrib]
  simp

open Classical

theorem gate_mean_char {ι : Type*} [Fintype ι] (s : Finset ι) :
    gateMean (character s) = if s = ∅ then 1 else 0 := by
  classical
  by_cases hs : s = ∅
  · subst s
    simp [gateMean, average, character]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have H (x : Cube ι) : character s x = ∏ j, if j ∈ s then sign (x j) else 1 :=
      (Finset.prod_ite_mem_eq s _).symm
    have hz : (∑ x : Cube ι, ∏ j, if j ∈ s then sign (x j) else 1) = 0 := by
      rw [← Fintype.prod_sum (fun j (b : Bool) => if j ∈ s then sign b else 1)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi, sign]
    simp only [gateMean, average, H, hz, mul_zero, if_neg hs]

noncomputable def gateFiber {ι κ : Type*} [Fintype κ] (s : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter (fun j => (i,j) ∈ s)

def gatePairEmb {ι κ : Type*} (i : ι) : κ ↪ ι × κ :=
  ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem gatePairEmb_apply {ι κ : Type*} (i : ι) (j : κ) :
    gatePairEmb i j = (i,j) := rfl

theorem gate_fiber_map {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (s : Finset (ι × κ)) (i : ι) :
    (gateFiber s i).map (gatePairEmb i) = s.filter (fun p => p.1 = i) := by
  classical
  ext ⟨a,b⟩
  by_cases h : a = i
  · subst a
    simp [gateFiber, Finset.mem_map]
  · simp [gateFiber, Finset.mem_map, h, Ne.symm h]

theorem gate_fiber_char {ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset (ι × κ))
    (z : Cube (ι × κ)) :
    character s z = ∏ i, character (gateFiber s i) (fun j => z (i,j)) := by
  classical
  unfold character
  rw [← Finset.prod_fiberwise s Prod.fst (fun p => sign (z p))]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ p ∈ (gateFiber s i).map (gatePairEmb i), sign (z p) := by
      apply Finset.prod_congr _ (fun _ _ => rfl)
      rw [gate_fiber_map s i] <;> ext p <;> simp only [Finset.mem_filter]
    _ = _ := by simp only [Finset.prod_map, gatePairEmb_apply]

theorem gate_fiber_card {ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset (ι × κ)) :
    s.card = ∑ i, (gateFiber s i).card := by
  classical
  have hi (i : ι) : (s.filter (fun p => p.1 = i)).card = (gateFiber s i).card := by
    calc
      _ = ((gateFiber s i).map (gatePairEmb i)).card := by
        apply congrArg Finset.card
        rw [gate_fiber_map s i] <;> ext p <;> simp only [Finset.mem_filter]
      _ = _ := by simp
  simpa [hi] using (Finset.sum_fiberwise s Prod.fst (fun _ => (1 : ℕ))).symm

theorem gate_empty_iff {ι κ : Type*} [Fintype κ] (s : Finset (ι × κ)) (i : ι) :
    gateFiber s i = ∅ ↔ i ∉ s.image Prod.fst := by
  classical
  constructor
  · intro h hi
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    have hb : b ∈ gateFiber s a := by simpa [gateFiber] using hp
    simp [h] at hb
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact h (Finset.mem_image.mpr ⟨(i,b), (Finset.mem_filter.mp hb).2, rfl⟩)

noncomputable def gateBit (r : ℝ) : Bool := decide (r = -1)

theorem gate_bit_sign {α : Type*} {g : α → ℝ} (hb : IsBoolean g) (x : α) :
    sign (gateBit (g x)) = g x := by
  rcases hb x with h | h <;> norm_num [h, gateBit, sign]

noncomputable def gateComp {ι κ : Type*} (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (z : Cube (ι × κ)) : ℝ := f (fun i => gateBit (g (fun j => z (i,j))))

theorem gate_term {ι κ : Type*} [Fintype ι] [Fintype κ] {g : Cube κ → ℝ}
    (hb : IsBoolean g) (s : Finset (ι × κ)) (t : Finset ι) :
    gateMean (fun z : Cube (ι × κ) =>
      character t (fun i => gateBit (g (fun j => z (i,j)))) * character s z) =
    ∏ i, if i ∈ t then fourierCoeff g (gateFiber s i) else
      if gateFiber s i = ∅ then 1 else 0 := by
  classical
  let h (i : ι) (x : Cube κ) := (if i ∈ t then g x else 1) * character (gateFiber s i) x
  calc
    _ = gateMean (fun z : Cube (ι × κ) => ∏ i, h i (fun j => z (i,j))) := by
      congr 1
      funext z
      simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, gate_fiber_char s z]
      unfold character
      simp only [gate_bit_sign hb]
    _ = ∏ i, gateMean (h i) := gate_tensor h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ t <;> simp [h, hi, gate_coeff_mean, gate_mean_char]

theorem gate_comp_formula {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) {g : Cube κ → ℝ} (hb : IsBoolean g) (hg : fourierCoeff g ∅ = 0)
    (s : Finset (ι × κ)) :
    fourierCoeff (gateComp f g) s =
      fourierCoeff f (s.image Prod.fst) * ∏ i ∈ s.image Prod.fst, fourierCoeff g (gateFiber s i) := by
  classical
  let T := s.image Prod.fst
  let q (t : Finset ι) (i : ι) := if i ∈ t then fourierCoeff g (gateFiber s i) else
      if gateFiber s i = ∅ then 1 else 0
  have H : fourierCoeff (gateComp f g) s = ∑ t : Finset ι, fourierCoeff f t * ∏ i, q t i := by
    calc
      _ = gateMean (fun z : Cube (ι × κ) => ∑ t : Finset ι, fourierCoeff f t *
          (character t (fun i => gateBit (g (fun j => z (i,j)))) * character s z)) := by
        rw [gate_coeff_mean]
        congr 1
        funext z
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, gate_expand]
        rfl
      _ = _ := by
        rw [gate_mean_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [gate_mean_scale, gate_term hb]
  rw [H, Finset.sum_eq_single T]
  · congr 1
    change (∏ i, q T i) = ∏ i ∈ T, fourierCoeff g (gateFiber s i)
    rw [← Finset.prod_ite_mem_eq T]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ T
    · simp [q, hi]
    · simp [q, hi, (gate_empty_iff s i).2 hi]
  · intro t _ hne
    suffices h : (∏ i, q t i) = 0 by rw [h, mul_zero]
    by_contra hp
    apply hne
    ext i
    have hi' : q t i ≠ 0 := fun hh => hp (Finset.prod_eq_zero (Finset.mem_univ i) hh)
    by_cases hi : i ∈ t <;> by_cases hj : i ∈ T
    · simp [hi,hj]
    · simp [q, hi, (gate_empty_iff s i).2 hj, hg] at hi'
    · have he : gateFiber s i ≠ ∅ := fun he => (gate_empty_iff s i).1 he hj
      simp [q, hi, he] at hi'
    · simp [hi,hj]
  · simp

theorem gate_comp_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) {g : Cube κ → ℝ} (hb : IsBoolean g) (hg : fourierCoeff g ∅ = 0) :
    fourierDegree (gateComp f g) ≤ fourierDegree f * fourierDegree g := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [gate_comp_formula f hb hg] at hn
  let T := s.image Prod.fst
  have ho : T.card ≤ fourierDegree f := gate_card_le (left_ne_zero_of_mul hn)
  have hi (i : ι) (h : i ∈ T) : (gateFiber s i).card ≤ fourierDegree g :=
    gate_card_le (fun he => (right_ne_zero_of_mul hn) (Finset.prod_eq_zero h he))
  calc
    s.card = ∑ i, (gateFiber s i).card := gate_fiber_card s
    _ = ∑ i ∈ T, (gateFiber s i).card := by
      rw [← Finset.sum_ite_mem_eq T]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ T
      · simp [h]
      · simp [h, (gate_empty_iff s i).2 h]
    _ ≤ ∑ _i ∈ T, fourierDegree g := Finset.sum_le_sum hi
    _ = T.card * fourierDegree g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ho

theorem gate_comp_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) {g : Cube κ → ℝ} (hb : IsBoolean g) (hg : fourierCoeff g ∅ = 0) :
    singletonSum (gateComp f g) = singletonSum f * singletonSum g := by
  classical
  unfold singletonSum
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : gateFiber {(i,j)} i = {j} := by ext a; simp [gateFiber]
  simp [gate_comp_formula f hb hg, he]

def gateRename {ι κ : Type*} (e : ι ≃ κ) (f : Cube ι → ℝ) (x : Cube κ) : ℝ :=
  f (fun i => x (e i))

theorem gate_mean_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Cube κ ≃ Cube ι) (h : Cube ι → ℝ) :
    gateMean (fun x => h (a x)) = gateMean h := by
  classical
  suffices H : ∀ (A : Fintype (Cube κ)) (B : Fintype (Cube ι)),
      @average _ A (fun x => h (a x)) = @average _ B h by apply H
  intro A B
  unfold average
  rw [Fintype.card_congr a, a.sum_comp h]

theorem gate_rename_coeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (gateRename e f) (s.map e.toEmbedding) = fourierCoeff f s := by
  classical
  let a : Cube κ ≃ Cube ι :=
    { toFun := fun x i => x (e i)
      invFun := fun x j => x (e.symm j)
      left_inv := by intro x; funext j; simp
      right_inv := by intro x; funext i; simp }
  calc
    _ = gateMean (fun x => (fun y => f y * character s y) (a x)) := by
      rw [gate_coeff_mean]
      congr 1
      funext x
      change f (fun i => x (e i)) * character (s.map e.toEmbedding) x =
        f (fun i => x (e i)) * character s (fun i => x (e i))
      simp [character, Finset.prod_map]
    _ = _ := gate_mean_equiv a (fun y => f y * character s y)

theorem gate_rename_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : Cube ι → ℝ) : singletonSum (gateRename e f) = singletonSum f := by
  classical
  unfold singletonSum
  rw [← e.sum_comp (fun j => fourierCoeff (gateRename e f) {j})]
  apply Finset.sum_congr rfl
  intro i _
  simpa using gate_rename_coeff e f {i}

theorem gate_rename_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : Cube ι → ℝ) : fourierDegree (gateRename e f) ≤ fourierDegree f := by
  classical
  apply Finset.sup_le
  intro t ht
  obtain ⟨s, rfl⟩ := e.finsetCongr.surjective t
  have hn := (Finset.mem_filter.mp ht).2
  rw [Equiv.finsetCongr_apply, gate_rename_coeff] at hn
  simpa only [Equiv.finsetCongr_apply, Finset.card_map] using gate_card_le hn

theorem gate_powers {m : ℕ} {g : Cube (Fin m) → ℝ} (hb : IsBoolean g)
    (hz : fourierCoeff g ∅ = 0) (k : ℕ) :
    ∃ n : ℕ, ∃ f : Cube (Fin n) → ℝ, IsBoolean f ∧
      singletonSum f = singletonSum g ^ (k+1) ∧ fourierDegree f ≤ fourierDegree g ^ (k+1) := by
  classical
  induction k with
  | zero => exact ⟨m, g, hb, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨n,f,hf,hs,hd⟩ := ih
    let e := Fintype.equivFin (Fin n × Fin m)
    refine ⟨_, gateRename e (gateComp f g), ?_, ?_, ?_⟩
    · exact fun x => hf _
    · rw [gate_rename_sum, gate_comp_sum f hb hz, hs, pow_succ _ (k+1)]
    · calc
        _ ≤ _ := gate_rename_degree e (gateComp f g)
        _ ≤ _ := gate_comp_degree f hb hz
        _ ≤ fourierDegree g ^ (k+1) * fourierDegree g := Nat.mul_le_mul_right _ hd
        _ = _ := (pow_succ _ _).symm

theorem gate_balanced_seed_not_P {n : ℕ} {g : Cube (Fin n) → ℝ} (hb : IsBoolean g)
    (hz : fourierCoeff g ∅ = 0) (hseed : Real.sqrt (fourierDegree g) < singletonSum g) :
    ¬ P := by
  intro hP
  obtain ⟨C, hC⟩ := hP
  have hd : fourierDegree g ≠ 0 := by
    intro hd
    simp [gate_zero_sum hd, hd] at hseed
  let a := Real.sqrt (fourierDegree g)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  let r := singletonSum g / a
  have hr : 1 < r := (one_lt_div ha).2 hseed
  let M := max C 1
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M hr
  obtain ⟨m,f,hf,hs,hdeg⟩ := gate_powers hb hz k
  have hp (j : ℕ) : Real.sqrt ((fourierDegree g : ℝ)^j) = a^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hn : 0 ≤ (fourierDegree g : ℝ)^j := by positivity
      rw [pow_succ, Real.sqrt_mul hn, ih, pow_succ]
  have hupper : singletonSum g ^ (k+1) ≤ M * a^(k+1) := calc
    _ = singletonSum f := hs.symm
    _ ≤ C * Real.sqrt (fourierDegree f) := hC m f hf
    _ ≤ M * Real.sqrt (fourierDegree f) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ M * Real.sqrt ((fourierDegree g : ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hdeg)) hM
    _ = _ := by rw [hp]
  have hrat : r^(k+1) ≤ M := by
    change (singletonSum g / a)^(k+1) ≤ M
    rwa [div_pow, div_le_iff₀ (pow_pos ha _)]
  have hmono : r^k ≤ r^(k+1) := by
    rw [pow_succ]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hr.le (pow_nonneg (zero_le_one.trans hr.le) k)
  exact (not_lt_of_ge hrat) (hk.trans_le hmono)

theorem gate_reduction : ¬ P ↔ ∃ n : ℕ, ∃ g : Cube (Fin n) → ℝ,
    IsBoolean g ∧ GateOdd g ∧ Real.sqrt (fourierDegree g) < singletonSum g := by
  constructor
  · intro hn
    by_contra h
    exact hn (gate_no_seed_implies_P (fun n g hb ho =>
      le_of_not_gt (fun hs => h ⟨n, g, hb, ho, hs⟩)))
  · rintro ⟨n,g,hb,ho,hseed⟩
    exact gate_balanced_seed_not_P hb (gate_odd_balanced ho) hseed



end Problem
