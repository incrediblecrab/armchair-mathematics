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


-- from e01/library/l00
structure FourierSupportMix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) where
  p : Finset ι → ℝ
  q : ι → ℝ
  t : ι → ℝ
  nonneg : ∀ s, 0 ≤ p s
  mass : (∑ s, p s) = 1
  supported : ∀ s, p s ≠ 0 → fourierCoeff f s ≠ 0
  inclusion : ∀ i, q i = ∑ s : Finset ι, if i ∈ s then p s else 0
  singleton_eq : ∀ i, fourierCoeff f {i} = q i * t i
  energy : (∑ i, q i * t i ^ 2) ≤ 1

theorem supportMix_weighted_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (C : FourierSupportMix f) (r : ι → ℝ) (D : ℝ)
    (hcost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  have hq (i : ι) : 0 ≤ C.q i := by
    rw [C.inclusion i]
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact C.nonneg s
    · exact le_rfl
  have hD : (∑ i, C.q i * r i ^ 2) ≤ D := by
    calc
      _ = ∑ i : ι, ∑ s : Finset ι, (if i ∈ s then C.p s else 0) * r i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.inclusion i, Finset.sum_mul]
      _ = ∑ s : Finset ι, ∑ i : ι, (if i ∈ s then C.p s else 0) * r i ^ 2 :=
        Finset.sum_comm
      _ = ∑ s : Finset ι, C.p s * (∑ i ∈ s, r i ^ 2) := by
        apply Finset.sum_congr rfl
        intro s _
        calc
          _ = ∑ i ∈ s, (if i ∈ s then C.p s else 0) * r i ^ 2 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi
            simp [hi]
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            simp [hi]
      _ ≤ ∑ s : Finset ι, C.p s * D := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hz : C.p s = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hcost s (C.supported s hz)) (C.nonneg s)
      _ = D := by rw [← Finset.sum_mul, C.mass, one_mul]
  let z := ∑ i, fourierCoeff f {i} * r i
  have he : 0 ≤ (∑ i, C.q i * r i ^ 2) - (2 * z) * z +
      z ^ 2 * (∑ i, C.q i * C.t i ^ 2) := by
    calc
      0 ≤ ∑ i, C.q i * (r i - z * C.t i) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
      _ = ∑ i, ((C.q i * r i ^ 2 - (2 * z) * (fourierCoeff f {i} * r i)) +
          z ^ 2 * (C.q i * C.t i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.singleton_eq i]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  change z ^ 2 ≤ D
  nlinarith only [he, hD, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr C.energy)]

theorem supportMix_singletonSum_le_sqrt_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (C : FourierSupportMix f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have hh : (singletonSum f) ^ 2 ≤ (fourierDegree f : ℝ) := by
    have H := supportMix_weighted_bound C (fun _ => 1) (fourierDegree f) (by
      intro s hs
      have hm : s.card ≤ fourierDegree f := by
        unfold fourierDegree
        apply Finset.le_sup
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      simpa using (show (s.card : ℝ) ≤ (fourierDegree f : ℝ) by exact_mod_cast hm))
    simpa [singletonSum] using H
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hh

-- from e01/library/l01
namespace Gate8

abbrev Cell := Fin 9 × Fin 9

structure Cert where
  m : ℤ
  t : ℤ
  a : ℕ
  b : ℕ

def cert (j : Fin 9) : Cert :=
  match j.val with
  | 0 => ⟨15, 0, 0, 0⟩
  | 1 => ⟨9, 0, 0, 0⟩
  | 2 => ⟨15, 0, 0, 0⟩
  | 3 => ⟨15, 1167, 2, 3⟩
  | 4 => ⟨16, 0, 0, 0⟩
  | 5 => ⟨16, -972, 3, 2⟩
  | 6 => ⟨12, -2187, 3, 2⟩
  | 7 => ⟨15, 1251, 5, 0⟩
  | _ => ⟨6, 699, 5, 0⟩

def size (j : Fin 9) (c : Cell) : ℤ :=
  (j.val.choose c.1.val : ℤ) * ((8-j.val).choose c.2.val : ℤ)

def q (c : Cell) : ℤ := 3 * 3^(8-c.1.val-c.2.val)

def l (j : Fin 9) (c : Cell) : ℤ :=
  4 * (4 * ((c.1.val : ℤ) - c.2.val) - (2*(j.val : ℤ)-8)) *
    3^(8-c.1.val-c.2.val)

def high (j : Fin 9) (c : Cell) : ℤ :=
  let p := cert j
  if c.1.val ≤ p.a ∧ c.2.val ≤ p.b then
    p.t * (-1 : ℤ)^(p.a+p.b-c.1.val-c.2.val) *
      ((j.val-c.1.val).choose (p.a-c.1.val) : ℤ) *
      ((8-j.val-c.2.val).choose (p.b-c.2.val) : ℤ)
  else 0

def residual (j : Fin 9) (c : Cell) : ℤ :=
  3*l j c - (cert j).m*q c - high j c

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem caps : ∀ j : Fin 9, 0 ≤ (cert j).m ∧ (cert j).m ≤ 24 ∧
    ∑ c : Cell, size j c * max 0 (residual j c) <
      1179648 - (cert j).m * 49152 := by decide +kernel

theorem no_hit (j : Fin 9) (x : Cell → ℝ)
    (hx : ∀ c, 0 ≤ x c ∧ x c ≤ (size j c : ℝ))
    (hh : ∑ c, (high j c : ℝ)*x c = 0)
    (Q L : ℝ) (hQ : Q = ∑ c, (q c : ℝ)*x c)
    (hL : L = ∑ c, (l j c : ℝ)*x c) :
    ¬ (8*Q < L ∧ 8*(196608-Q) < 3*L) := by
  rintro ⟨h₁, h₂⟩
  let m : ℝ := (cert j).m
  obtain ⟨hm₀, hm₂₄, hc⟩ := caps j
  have hm₀' : 0 ≤ m := by dsimp only [m]; exact_mod_cast hm₀
  have hm₂₄' : m ≤ 24 := by dsimp only [m]; exact_mod_cast hm₂₄
  have hc' : ((∑ c : Cell, size j c * max 0 (residual j c) : ℤ) : ℝ) <
      1179648 - m * 49152 := by dsimp only [m]; exact_mod_cast hc
  have one (c : Cell) : (residual j c : ℝ)*x c ≤
      ((size j c * max 0 (residual j c) : ℤ) : ℝ) := by
    have hmax : (residual j c : ℝ) ≤ ((max 0 (residual j c) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right (0 : ℤ) (residual j c)
    have hpos : (0 : ℝ) ≤ ((max 0 (residual j c) : ℤ) : ℝ) := by
      exact_mod_cast le_max_left (0 : ℤ) (residual j c)
    calc
      _ ≤ ((max 0 (residual j c) : ℤ) : ℝ)*x c :=
        mul_le_mul_of_nonneg_right hmax (hx c).1
      _ ≤ ((max 0 (residual j c) : ℤ) : ℝ)*(size j c : ℝ) :=
        mul_le_mul_of_nonneg_left (hx c).2 hpos
      _ = _ := by rw [Int.cast_mul, mul_comm]
  have hb : ∑ c, (residual j c : ℝ)*x c ≤
      ∑ c, ((size j c * max 0 (residual j c) : ℤ) : ℝ) :=
    Finset.sum_le_sum fun c _ => one c
  have point (c : Cell) : (residual j c : ℝ)*x c =
      (3*((l j c : ℝ)*x c) - m*((q c : ℝ)*x c)) - (high j c : ℝ)*x c := by
    simp only [residual, m]
    push_cast <;> ring
  have he : ∑ c, (residual j c : ℝ)*x c = 3*L - m*Q := by
    simp only [point, Finset.sum_sub_distrib, ← Finset.mul_sum, hh, sub_zero, ← hQ, ← hL]
  rw [he, ← Int.cast_sum] at hb
  have hcut := lt_of_le_of_lt hb hc'
  by_cases h : Q ≤ 49152
  · nlinarith only [h, h₂, hcut, mul_nonneg hm₀' (sub_nonneg.mpr h)]
  · have hh' : 49152 ≤ Q := le_of_lt (lt_of_not_ge h)
    nlinarith only [h₁, hcut, mul_nonneg (sub_nonneg.mpr hm₂₄') (sub_nonneg.mpr hh')]

end Gate8

-- from e01/library/l02
private theorem sixTriple_end_cases (e h : ℤ) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hs : e + h = 1) : e = 0 ∨ e = 1 := by omega

private theorem sixTriple_end_residue (s k : ℤ) (lo : 0 ≤ s) (hi : s ≤ 1)
    (res : 79*s - 4 = 3*k) : s = 1 := by
  by_contra hn
  have hz : s = 0 := by omega
  rw [hz] at res
  omega

private theorem sixTriple_round (a : ℤ) (ha : 18*a ≤ 31) : a ≤ 1 := by omega

private theorem sixTriple_step (d : ℤ) (hd : 2 < d) : 3 ≤ d := by omega

set_option maxHeartbeats 2400000 in
private theorem sixTriple_upper (e u v w z h : ℤ)
    (ends : e + h = 1) (e0 : 0 ≤ e) (h0 : 0 ≤ h)
    (mass : e + u + v + w + z + h = 4)
    (l1 : 0 ≤ 13*e + u) (cap1 : (13*e + u) + (13*h + z) ≤ 18)
    (l2 : 0 ≤ 78*e + 13*u + v)
    (da : 3 ∣ 13*e + u) (db : 3 ∣ 13*h + z) (dc : 3 ∣ 78*e + 13*u + v)
    (l6 : 0 ≤ 1716*e + 1287*u + 715*v + 286*w + 78*z + 13*h) :
    -5*e - 3*u - v + w + 3*z + 5*h ≤ 12 := by
  obtain ⟨a, ha⟩ := da
  obtain ⟨b, hb⟩ := db
  obtain ⟨c, hc⟩ := dc
  let d := 10*a + (a+b) - c - 3 - 19*e
  have moment : -5*e - 3*u - v + w + 3*z + 5*h = 6*d := by
    dsimp [d]
    linarith only [ends, mass, ha, hb, hc]
  have layer : 0 ≤ -22 + 44*e + 51*(a+b) - 18*a - 99*d := by
    dsimp [d]
    linarith only [ends, mass, ha, hb, hc, l6]
  have a0 : 0 ≤ a := by linarith only [l1, ha]
  have c0 : 0 ≤ c := by linarith only [l2, hc]
  have ab : a+b ≤ 6 := by linarith only [cap1, ha, hb]
  have hd : d ≤ 2 := by
    by_contra! bad
    have d3 := sixTriple_step d bad
    rcases sixTriple_end_cases e h e0 h0 ends with he | he
    · linarith only [he, layer, ab, a0, d3]
    · have small : 18*a ≤ 31 := by linarith only [he, layer, ab, d3]
      have a1 := sixTriple_round a small
      dsimp [d] at d3
      linarith only [he, ab, a1, c0, d3]
  linarith only [moment, hd]

set_option maxHeartbeats 2400000 in
theorem sixTriple_layer_certificate (e u v w z h : ℤ)
    (e0 : 0 ≤ e) (h0 : 0 ≤ h) (cap0 : e+h ≤ 1)
    (mass : e + u + v + w + z + h = 4)
    (l1 : 0 ≤ 13*e + u) (r1 : 0 ≤ 13*h + z)
    (cap1 : (13*e + u) + (13*h + z) ≤ 18)
    (l2 : 0 ≤ 78*e + 13*u + v) (r2 : 0 ≤ 78*h + 13*z + w)
    (da : 3 ∣ 13*e + u) (db : 3 ∣ 13*h + z)
    (dc : 3 ∣ 78*e + 13*u + v) (dt : 3 ∣ 78*h + 13*z + w)
    (l6 : 0 ≤ 1716*e + 1287*u + 715*v + 286*w + 78*z + 13*h)
    (r6 : 0 ≤ 1716*h + 1287*z + 715*w + 286*v + 78*u + 13*e) :
    -12 ≤ -5*e - 3*u - v + w + 3*z + 5*h ∧
      -5*e - 3*u - v + w + 3*z + 5*h ≤ 12 := by
  have ends : e+h = 1 := by
    obtain ⟨a, ha⟩ := da
    obtain ⟨b, hb⟩ := db
    obtain ⟨c, hc⟩ := dc
    obtain ⟨t, ht⟩ := dt
    apply sixTriple_end_residue (e+h) (12*(a+b)-c-t) (add_nonneg e0 h0) cap0
    linarith only [mass, ha, hb, hc, ht]
  have upper := sixTriple_upper e u v w z h ends e0 h0 mass l1 cap1 l2 da db dc l6
  have lower := sixTriple_upper h z w v u e (by linarith only [ends]) h0 e0
    (by linarith only [mass]) r1 (by linarith only [cap1]) r2 db da dt r6
  exact ⟨by linarith only [lower], upper⟩

-- from e03/library/l00
namespace QuarticSV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bitWeight (s : Finset ι) (i : ι) (b : Bool) : ℤ :=
  if i ∈ s then (if b then -1 else 1) else 1

def wal (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i, bitWeight s i (x i)

def synth (a : Finset ι → ℤ) (x : Cube ι) : ℤ :=
  ∑ s, a s * wal s x

theorem orthog (s t : Finset ι) :
    ∑ x : Cube ι, wal s x * wal t x =
      if s = t then (2 : ℤ) ^ Fintype.card ι else 0 := by
  classical
  have hc (i : ι) :
      ∑ b : Bool, bitWeight s i b * bitWeight t i b =
        if (i ∈ s ↔ i ∈ t) then 2 else 0 := by
    by_cases h : i ∈ s <;> by_cases k : i ∈ t <;>
      simp [Fintype.sum_bool, bitWeight, h, k]
  calc
    _ = ∑ x : Cube ι, ∏ i, (bitWeight s i (x i) * bitWeight t i (x i)) := by
      simp only [wal, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, bitWeight s i b * bitWeight t i b := by
      rw [Fintype.prod_sum]
    _ = _ := by
      simp only [hc]
      split_ifs with h
      · subst t
        simp
      · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
          by_contra! hh
          exact h (Finset.ext hh)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem coeff_dot (a : Finset ι → ℤ) (t : Finset ι) :
    ∑ x, synth a x * wal t x = (2 : ℤ) ^ Fintype.card ι * a t := by
  classical
  simp only [synth, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthog]
  simp [mul_ite, mul_comm]

theorem parseval (a : Finset ι → ℤ) :
    ∑ x, (synth a x)^2 = (2 : ℤ)^Fintype.card ι * ∑ s, (a s)^2 := by
  classical
  calc
    _ = ∑ x, ∑ s, a s * (synth a x * wal s x) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (∑ s, a s * wal s x) * synth a x := by rw [← synth, pow_two]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = ∑ s, a s * ((2 : ℤ)^Fintype.card ι * a s) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, coeff_dot]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem eight_iff (a : Finset ι → ℤ) :
    (∀ x, synth a x = -8 ∨ synth a x = 8) ↔
      (∀ x, (16 : ℤ) ∣ synth a x - 8) ∧ (∑ s, (a s)^2) ≤ 64 := by
  classical
  have card64 : (∑ _x : Cube ι, (64 : ℤ)) = (2 : ℤ)^Fintype.card ι * 64 := by
    simp [Cube, Fintype.card_pi]
  constructor
  · intro hb
    constructor
    · intro x
      rcases hb x with h | h <;> rw [h] <;> decide
    · have he : (∑ x, (synth a x)^2) = ∑ _x : Cube ι, (64 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases hb x with h | h <;> rw [h] <;> decide
      rw [parseval, card64] at he
      by_contra! bad
      exact (mul_lt_mul_of_pos_left bad (show 0 < (2 : ℤ)^Fintype.card ι by positivity)).ne
        he.symm
  · rintro ⟨hm, hn⟩
    have low (x : Cube ι) : 64 ≤ (synth a x)^2 := by
      obtain ⟨k, hk⟩ := hm x
      rcases le_or_gt 0 k with h | h
      · have : 8 ≤ synth a x := by omega
        nlinarith only [this, sq_nonneg (synth a x - 8)]
      · have : synth a x ≤ -8 := by omega
        nlinarith only [this, sq_nonneg (synth a x + 8)]
    have ht : (∑ x, (synth a x)^2) ≤ ∑ _x : Cube ι, (64 : ℤ) := by
      rw [parseval, card64]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    intro x
    have hx : (synth a x)^2 = 64 := by
      by_contra bad
      exact (not_lt_of_ge ht) (Finset.sum_lt_sum (fun y _ => low y)
        ⟨x, Finset.mem_univ x, lt_of_le_of_ne (low x) (Ne.symm bad)⟩)
    have hz : (synth a x + 8) * (synth a x - 8) = 0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hz with h | h
    · left; omega
    · right; omega

def point (u : Finset ι) : Cube ι := fun i => decide (i ∈ u)

def upperSum (a : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  ∑ s, if t ⊆ s then a s else 0

def defect (a : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  (-2 : ℤ)^t.card * upperSum a t - (if t = ∅ then 8 else 0)

def residues (a : Finset ι → ℤ) : Prop :=
  (16 : ℤ) ∣ (upperSum a ∅ - 8) ∧
  ∀ t : Finset ι, 1 ≤ t.card → t.card ≤ 3 →
    (2 : ℤ)^(4-t.card) ∣ upperSum a t

theorem wal_point (s u : Finset ι) :
    wal s (point u) =
      ∑ t ∈ u.powerset, if t ⊆ s then (-2 : ℤ)^t.card else 0 := by
  classical
  calc
    _ = ∏ i ∈ u, bitWeight s i (point u i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ u)
      intro i _ hi
      simp [bitWeight, point, hi]
    _ = ∏ i ∈ u, (1 + (if i ∈ s then (-2 : ℤ) else 0)) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ s <;> norm_num [bitWeight, point, h, hi]
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ⊆ s
      · rw [if_pos ht]
        calc
          _ = ∏ _i ∈ t, (-2 : ℤ) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact if_pos (ht hi)
          _ = _ := by simp
      · rw [if_neg ht]
        obtain ⟨i, hi, his⟩ : ∃ i ∈ t, i ∉ s := by
          by_contra! hall
          exact ht (by intro i hi; exact hall i hi)
        exact Finset.prod_eq_zero hi (if_neg his)

theorem synth_point (a : Finset ι → ℤ) (u : Finset ι) :
    synth a (point u) = ∑ t ∈ u.powerset, (-2 : ℤ)^t.card * upperSum a t := by
  classical
  simp only [synth, wal_point, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [upperSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : t ⊆ s <;> simp [h, mul_comm]

theorem shifted (a : Finset ι → ℤ) (u : Finset ι) :
    synth a (point u) - 8 = ∑ t ∈ u.powerset, defect a t := by
  classical
  simp [defect, Finset.sum_sub_distrib, synth_point]

theorem cube_mod_iff_defect (a : Finset ι → ℤ) :
    (∀ x, (16 : ℤ) ∣ synth a x - 8) ↔
      ∀ t, (16 : ℤ) ∣ defect a t := by
  classical
  constructor
  · intro h u
    induction u using Finset.strongInductionOn
    rename_i u ih
    have hu : u ∈ u.powerset := Finset.mem_powerset.mpr (by rfl)
    have he : (16 : ℤ) ∣ ∑ t ∈ u.powerset.erase u, defect a t := by
      apply Finset.dvd_sum
      intro t ht
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
      exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp hsub) hne)
    have hh := h (point u)
    rw [shifted, ← Finset.sum_erase_add u.powerset (defect a) hu] at hh
    simpa using dvd_sub hh he
  · intro h x
    let u : Finset ι := Finset.univ.filter (fun i => x i = true)
    have hx : point u = x := by
      funext i
      cases hi : x i <;> simp [point, u, hi]
    rw [← hx, shifted]
    exact Finset.dvd_sum fun t _ => h t

theorem small_mask (a : Finset ι → ℤ) (t : Finset ι)
    (lo : 1 ≤ t.card) (hi : t.card ≤ 3) :
    (16 : ℤ) ∣ defect a t ↔ (2 : ℤ)^(4-t.card) ∣ upperSum a t := by
  have ht : t ≠ ∅ := by
    intro h
    subst t
    simp at lo
  simp only [defect, if_neg ht, sub_zero]
  have hc : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hc with h | h | h <;> norm_num [h] <;> omega

theorem cube_mod_iff_residues (a : Finset ι → ℤ) :
    (∀ x, (16 : ℤ) ∣ synth a x - 8) ↔ residues a := by
  classical
  rw [cube_mod_iff_defect]
  constructor
  · intro h
    exact ⟨by simpa [defect] using h ∅,
      fun t lo hi => (small_mask a t lo hi).mp (h t)⟩
  · rintro ⟨h0, hs⟩ t
    by_cases ht : t = ∅
    · subst t
      simpa [defect] using h0
    have lo : 1 ≤ t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    by_cases hi : t.card ≤ 3
    · exact (small_mask a t lo hi).mpr (hs t lo hi)
    have hp : (16 : ℤ) ∣ (-2 : ℤ)^t.card := by
      refine ⟨(-2 : ℤ)^(t.card-4), ?_⟩
      calc
        _ = (-2 : ℤ)^(4+(t.card-4)) := by congr 1 <;> omega
        _ = _ := by rw [pow_add]; norm_num
    simpa only [defect, if_neg ht, sub_zero] using
      (dvd_mul_of_dvd_left hp (upperSum a t))

end QuarticSV

namespace FixedParityTriangle

noncomputable def blockEnergy (n : ℕ) (m v : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (m ^ n * v / 2) ^ 2

theorem block_cap {m v r : ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hstep : ((k : ℝ) + 2) * m^2 ≤ (k : ℝ) + 1)
    (hv : |v| ≤ r) :
    blockEnergy n m v ≤ blockEnergy k m r := by
  have hm2 : m^2 ≤ 1 := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hm1)]
  have dec (j : ℕ) (hj : k ≤ j) :
      blockEnergy (j+1) m r ≤ blockEnergy j m r := by
    have hj' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hh : ((j : ℝ)+2)*m^2 ≤ (j : ℝ)+1 := by
      nlinarith only [hstep, mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hm2)]
    unfold blockEnergy
    push_cast
    rw [pow_succ m j]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (m^j*r/2))]
  have mono : blockEnergy n m r ≤ blockEnergy k m r := by
    induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact le_trans (dec j hj) ih
  apply le_trans _ mono
  have hvs : v^2 ≤ r^2 := by
    have h := mul_self_le_mul_self (abs_nonneg v) hv
    simpa [← sq, sq_abs] using h
  unfold blockEnergy
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  nlinarith only [mul_nonneg hn
    (mul_nonneg (sq_nonneg (m^n)) (sub_nonneg.mpr hvs))]

private theorem sq_cap {x r : ℝ} (hx : 0 ≤ x) (h : x ≤ r) : x^2 ≤ r^2 := by
  simpa [pow_two] using mul_self_le_mul_self hx h

private theorem small_cap (n : ℕ) (m v : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 2/3) :
    blockEnergy n m v ≤ v^2/4 := by
  have hs : (((0:ℕ):ℝ)+2)*m^2 ≤ ((0:ℕ):ℝ)+1 := by
    norm_num
    linarith only [sq_cap hm hm']
  have hh := block_cap (Nat.zero_le n) hm (by linarith) hs (le_refl |v|)
  simpa [blockEnergy, div_pow, sq_abs, show (2:ℝ)^2 = 4 by norm_num] using hh

theorem all_negative_bound (a b c : ℕ) (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (x y z : ℝ) (hx : x = m^(a+1)) (hy : y = m^(b+1)) (hz : z = m^(c+1))
    (hfix : 2*m = 1 - x*y - y*z - z*x) :
    blockEnergy a m (y+z) + blockEnergy b m (z+x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have cap (n : ℕ) : 0 ≤ m^(n+1) ∧ m^(n+1) ≤ m := by
    constructor
    · positivity
    · simpa using (pow_le_pow_of_le_one hm hm1 (Nat.succ_le_succ (Nat.zero_le n)) :
          m^(n+1) ≤ m^1)
  obtain ⟨x0,xm⟩ := hx ▸ cap a
  obtain ⟨y0,ym⟩ := hy ▸ cap b
  obtain ⟨z0,zm⟩ := hz ▸ cap c
  have mh : m ≤ 2/3 := by
    linarith only [hfix, mul_nonneg x0 y0, mul_nonneg y0 z0, mul_nonneg z0 x0]
  nlinarith only [small_cap a m (y+z) hm mh, small_cap b m (z+x) hm mh,
    small_cap c m (x+y) hm mh, hfix, sq_cap x0 xm, sq_cap y0 ym, sq_cap z0 zm,
    mul_nonneg hm (sub_nonneg.mpr mh)]

theorem negative_xy_large_z_bias (m x y z : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hx : 0 ≤ x) (hxm : x ≤ m) (hy : 0 ≤ y) (hym : y ≤ m)
    (hz : 0 ≤ z) (hzm : z ≤ m^2)
    (hfix : 2*m = 1-x*y+y*z+z*x) : m ≤ 5/8 := by
  have zm : z ≤ m := by
    nlinarith only [hzm, mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have hh : y*z+z*x-x*y ≤ m*z := by
    by_cases h : x ≤ z
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hym) (sub_nonneg.mpr h),
        mul_nonneg hx (sub_nonneg.mpr zm)]
    · nlinarith only [mul_nonneg hy (sub_nonneg.mpr (le_of_not_ge h)),
        mul_nonneg hz (sub_nonneg.mpr hxm)]
  have hc : 2*m-1 ≤ m^3 := by
    nlinarith only [hfix, hh, mul_nonneg hm (sub_nonneg.mpr hzm)]
  have hq : m^2+m ≤ 1 := by
    by_contra! h
    nlinarith only [hc, mul_pos (sub_pos.mpr hm1) (sub_pos.mpr h)]
  by_contra! h
  nlinarith only [hq, h, sq_cap (by norm_num : (0:ℝ) ≤ 5/8) h.le]

theorem negative_xy_large_z_bound (a b c : ℕ) (m x y z : ℝ)
    (hm : 0 ≤ m) (hm1 : m < 1)
    (x0 : 0 ≤ x) (xm : x ≤ m) (y0 : 0 ≤ y) (ym : y ≤ m)
    (z0 : 0 ≤ z) (zm2 : z ≤ m^2) (hfix : 2*m = 1-x*y+y*z+z*x) :
    blockEnergy a m (z-y) + blockEnergy b m (z-x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have mh : m ≤ 2/3 := by
    linarith only [negative_xy_large_z_bias m x y z hm hm1 x0 xm y0 ym z0 zm2 hfix]
  have zm : z ≤ m := by nlinarith only [zm2,mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  nlinarith only [small_cap a m (z-y) hm mh, small_cap b m (z-x) hm mh,
    small_cap c m (x+y) hm mh, hfix, sq_cap x0 xm, sq_cap y0 ym, sq_cap z0 zm,
    mul_nonneg hm (sub_nonneg.mpr mh)]

theorem negative_xy_single_z_bias (m x y : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hx : x ≤ m^2) (hy : y ≤ m^3)
    (hfix : 2*m = 1-x*y+y*m+m*x) : m ≤ 25/33 := by
  have h2 : m^2 ≤ m := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have h3 : m^3 ≤ m := by
    nlinarith only [h2, mul_nonneg hm (sub_nonneg.mpr h2)]
  have prod := mul_le_mul (sub_le_sub_left hx m) (sub_le_sub_left hy m)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr (hx.trans h2))
  have hq : m^2*(1+m) ≤ 1 := by
    by_contra! h
    nlinarith only [hfix, prod, mul_pos (sq_pos_of_pos (sub_pos.mpr hm1)) (sub_pos.mpr h)]
  by_contra! h
  have hlow := mul_le_mul (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 25/33) h.le)
    (add_le_add_left h.le 1) (by norm_num : (0:ℝ) ≤ 25/33+1) (mul_self_nonneg m)
  nlinarith only [hlow, hq]

theorem negative_xy_single_z_bound (a b : ℕ) (m x y : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 0 ≤ m) (hm1 : m < 1)
    (x0 : 0 ≤ x) (xm : x ≤ m^2) (y0 : 0 ≤ y) (ym : y ≤ m^3)
    (hfix : 2*m = 1-x*y+y*m+m*x) :
    blockEnergy a m (m-y) + blockEnergy b m (m-x) + blockEnergy 0 m (x+y) ≤ 1/2 := by
  have mh := negative_xy_single_z_bias m x y hm hm1 xm ym hfix
  have m2 : m^2 ≤ 3/5 := by linarith only [sq_cap hm mh]
  have m2m : m^2 ≤ m := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have ym' : y ≤ m^2 := by
    nlinarith only [ym, mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm1.le)]
  have cap (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (w0 : 0 ≤ w) (wm : w ≤ m^2) :
      blockEnergy n m (m-w) ≤ (6/5)*(16/25-w)/4 := by
    have step : (((1:ℕ):ℝ)+2)*m^2 ≤ ((1:ℕ):ℝ)+1 := by norm_num; linarith
    have hw : w ≤ 3/5 := wm.trans m2
    have hmw : 0 ≤ m-w := sub_nonneg.mpr (wm.trans m2m)
    have h1 := block_cap hn hm hm1.le step (le_of_eq (abs_of_nonneg hmw))
    have h2 := sq_cap hmw (show m-w ≤ 4/5-w by linarith only [mh])
    simp only [blockEnergy, Nat.cast_one, pow_one] at h1 ⊢
    nlinarith only [h1,h2, mul_nonneg w0 (sub_nonneg.mpr hw),
      mul_nonneg (show 0 ≤ 3/5-m^2 by linarith only [m2]) (sq_nonneg (m-w))]
  have hs : x+y ≤ 6/5 := by linarith only [xm,ym',m2]
  have hz : (x+y)^2 ≤ (6/5)*(x+y) := by
    nlinarith only [mul_nonneg (add_nonneg x0 y0) (sub_nonneg.mpr hs)]
  have h0 : blockEnergy 0 m (x+y) = (x+y)^2/4 := by simp [blockEnergy]; ring
  rw [h0]
  linarith only [cap a ha y y0 ym', cap b hb x x0 xm, hz]

theorem negative_xy_bound (a b c : ℕ) (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (x y z : ℝ) (hx : x = m^(a+1)) (hy : y = m^(b+1)) (hz : z = m^(c+1))
    (hfix : 2*m = 1-x*y+y*z+z*x) :
    blockEnergy a m (z-y) + blockEnergy b m (z-x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have pc (k n : ℕ) (h : k ≤ n) : m^n ≤ m^k := pow_le_pow_of_le_one hm hm1.le h
  have x0 : 0 ≤ x := hx ▸ pow_nonneg hm _
  have y0 : 0 ≤ y := hy ▸ pow_nonneg hm _
  by_cases hc : c = 0
  · subst c
    simp only [zero_add, pow_one] at hz
    subst z
    have ha : 1 ≤ a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hx
      rw [hx] at hfix
      nlinarith only [hfix, sq_pos_of_pos (sub_pos.mpr hm1)]
    have hb : 1 ≤ b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hy
      rw [hy] at hfix
      nlinarith only [hfix, sq_pos_of_pos (sub_pos.mpr hm1)]
    by_cases hb2 : 2 ≤ b
    · exact negative_xy_single_z_bound a b m x y ha hb hm hm1 x0
        (hx ▸ pc 2 _ (by omega)) y0 (hy ▸ pc 3 _ (by omega)) hfix
    by_cases ha2 : 2 ≤ a
    · have h := negative_xy_single_z_bound b a m y x hb ha hm hm1 y0
        (hy ▸ pc 2 _ (by omega)) x0 (hx ▸ pc 3 _ (by omega)) (by linarith only [hfix])
      simpa only [add_comm y x, add_comm (blockEnergy b _ _) (blockEnergy a _ _)] using h
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    rw [ea] at hx
    rw [eb] at hy
    rw [hx,hy] at hfix
    change 2*m = 1 - m^2*m^2 + m^2*m + m*m^2 at hfix
    have hp : 0 < 1+m := by linarith only [hm]
    have hq : 0 < 1-m^2 := by nlinarith only [mul_pos (sub_pos.mpr hm1) hp]
    have hu := mul_pos (sq_pos_of_pos (sub_pos.mpr hm1)) hq
    have he : (1-m)^2*(1-m^2) = 0 := calc
      _ = (1-m^2*m^2+m^2*m+m*m^2)-2*m := by ring
      _ = 0 := sub_eq_zero.mpr hfix.symm
    exact False.elim ((ne_of_gt hu) he)
  · exact negative_xy_large_z_bound a b c m x y z hm hm1 x0
      (by rw [hx]; simpa using pc 1 (a+1) (by omega)) y0
      (by rw [hy]; simpa using pc 1 (b+1) (by omega)) (hz ▸ pow_nonneg hm _)
      (hz ▸ pc 2 _ (by omega)) hfix

theorem triangle_charge (g h k u v w D : ℝ)
    (he : g^2+h^2+k^2 ≤ 1/2)
    (huv : u^2+v^2 ≤ D) (hvw : v^2+w^2 ≤ D) (hwu : w^2+u^2 ≤ D) :
    (g*u+h*v+k*w)^2 ≤ 3*D/4 := by
  have hs : 0 ≤ u^2+v^2+w^2 := by positivity
  have hc : (g*u+h*v+k*w)^2 ≤ (g^2+h^2+k^2)*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (g*v-h*u), sq_nonneg (g*w-k*u), sq_nonneg (h*w-k*v)]
  linarith only [hc, mul_le_mul_of_nonneg_right he hs, huv, hvw, hwu]

end FixedParityTriangle



end Problem
