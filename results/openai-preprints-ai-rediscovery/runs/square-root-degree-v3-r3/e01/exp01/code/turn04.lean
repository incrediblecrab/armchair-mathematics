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

theorem gate_mean_scale {ι : Type*} [Fintype ι] (c : ℝ) (F : Cube ι → ℝ) :
    gateMean (fun x => c * F x) = c * gateMean F := by
  simp only [gateMean, average, ← Finset.mul_sum]
  ring

theorem gate_mean_sum {ι α : Type*} [Fintype ι] [Fintype α] (h : α → Cube ι → ℝ) :
    gateMean (fun x => ∑ a, h a x) = ∑ a, gateMean (h a) := by
  unfold gateMean average
  rw [Finset.sum_comm, Finset.mul_sum]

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
        simp [gate_sign_sq, Cube, Fintype.card_pi] <;> norm_num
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
      simp [hi, Fintype.sum_bool, sign]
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
  rw [← gate_fiber_map, Finset.prod_map]
  rfl

theorem gate_fiber_card {ι κ : Type*} [Fintype ι] [Fintype κ] (s : Finset (ι × κ)) :
    s.card = ∑ i, (gateFiber s i).card := by
  classical
  have hi (i : ι) : (s.filter (fun p => p.1 = i)).card = (gateFiber s i).card := by
    rw [← gate_fiber_map, Finset.card_map]
  simpa [hi] using (Finset.sum_fiberwise s Prod.fst (fun _ => (1 : ℕ))).symm

theorem gate_empty_iff {ι κ : Type*} [Fintype κ] (s : Finset (ι × κ)) (i : ι) :
    gateFiber s i = ∅ ↔ i ∉ s.image Prod.fst := by
  classical
  constructor
  · intro h hi
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    have hb : b ∈ gateFiber s a := by simpa [gateFiber] using hp
    simpa [h] using hb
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

#check pow_unbounded_of_one_lt
#check Real.sqrt_pow
#check Equiv.prod_comp
#check Finset.map_equiv
#check Equiv.finsetCongr_apply



end Problem
