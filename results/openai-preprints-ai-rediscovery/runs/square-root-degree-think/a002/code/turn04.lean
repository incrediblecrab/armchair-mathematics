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

-- library carried over from square-root-degree-v3-r1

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

-- from e05/library/l00
namespace Quintic14Triple

def kw (n d k : ℕ) : ℤ :=
  ∑ h ∈ Finset.range (min d k + 1),
    (-1 : ℤ)^h * (d.choose h : ℤ) * ((n-d).choose (k-h) : ℤ)

def rowOK (n k : ℕ) (s : ℤ) : Bool :=
  let t := 16 * (n.choose k : ℤ)
  decide (0 ≤ t-s ∧ t-s ≤ 2*t ∧ (32 : ℤ) ∣ t-s)

def spins : List ℤ := [1, -1]

def level2 (d k : ℕ) (x y g i j p : ℤ) : ℤ :=
  (g-i-j+p) * kw 12 d k +
  (x*(i-p) + y*(j-p)) * kw 12 (d-1) k +
  x*y*p * kw 12 (d-2) k

def pairOK (mixed : Bool) (b c : ℤ) : Bool :=
  let a : ℤ := if mixed then 3 else 2
  let v : ℤ := if mixed then -18 else -16
  let u : ℤ := if mixed then 31 else 14
  spins.all fun x => spins.all fun y => (List.range 13).all fun k =>
    rowOK 12 k ((34-a) * kw 12 1 k + (2*x+a*y) * kw 12 0 k +
      level2 3 k x y (-80) (-16) v b + level2 5 k x y 60 14 u c)

abbrev Edge := ℤ × ℤ × ℤ

def possiblePairs (mixed : Bool) : List Edge := do
  let i ← List.range 33
  let e ← ([0, 1] : List ℤ)
  let t : ℤ := if mixed then 1 else 0
  let b := (i : ℤ)-22
  let c := 8*(t-e)-b
  if pairOK mixed b c then pure (b,c,e) else []

def edge (mixed choice : Bool) : Edge :=
  if mixed then
    if choice then (-2,2,1) else (-4,12,0)
  else
    if choice then (-2,2,0) else (-4,4,0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pair_choices (mixed : Bool) :
    possiblePairs mixed = [edge mixed false, edge mixed true] := by
  cases mixed <;> decide +kernel

def level3 (d k : ℕ) (x y z g i j l p q r s : ℤ) : ℤ :=
  (g-i-j-l+p+q+r-s) * kw 11 d k +
  (x*(i-p-q+s) + y*(j-p-r+s) + z*(l-q-r+s)) * kw 11 (d-1) k +
  (x*y*(p-s) + x*z*(q-s) + y*z*(r-s)) * kw 11 (d-2) k +
  x*y*z*s * kw 11 (d-3) k

def tripleOK (p q r : Edge) (a : ℤ) (w : Bool) : Bool :=
  let e : ℤ := if w then 1 else 0
  let h := 4*(1-p.2.2-q.2.2-r.2.2+e)-a
  spins.all fun x => spins.all fun y => spins.all fun z => (List.range 12).all fun k =>
    rowOK 11 k (29 * kw 11 1 k + (2*x+2*y+3*z) * kw 11 0 k +
      level3 3 k x y z (-80) (-16) (-16) (-18) p.1 q.1 r.1 a +
      level3 5 k x y z 60 14 14 31 p.2.1 q.2.1 r.2.1 h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem triple_choices :
    ∀ (u v s w : Bool) (j : Fin 10),
      tripleOK (edge false u) (edge true v) (edge true s) ((j.val : ℤ)-5) w = false := by
  decide +kernel

private theorem pickEdge (mixed : Bool) (p : Edge) (hp : p ∈ possiblePairs mixed) :
    ∃ b : Bool, p = edge mixed b := by
  rcases (show p = edge mixed false ∨ p = edge mixed true by
    simpa [pair_choices] using hp) with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem no_AAB (p q r : Edge) (a : ℤ) (w : Bool)
    (hp : p ∈ possiblePairs false) (hq : q ∈ possiblePairs true)
    (hr : r ∈ possiblePairs true) (ha : a*(a+1) ≤ 20) :
    tripleOK p q r a w = false := by
  obtain ⟨u, rfl⟩ := pickEdge _ _ hp
  obtain ⟨v, rfl⟩ := pickEdge _ _ hq
  obtain ⟨s, rfl⟩ := pickEdge _ _ hr
  have hf : (a+5)*(a-4) ≤ 0 := by nlinarith only [ha]
  have lo : -5 ≤ a := by
    by_contra! h
    exact (not_lt_of_ge hf) (mul_pos_of_neg_of_neg (by omega) (by omega))
  have hi : a ≤ 4 := by
    by_contra! h
    exact (not_lt_of_ge hf) (mul_pos (by omega) (by omega))
  let j : Fin 10 := ⟨(a+5).toNat, by omega⟩
  have hj : (j.val : ℤ)-5 = a := by dsimp [j]; omega
  simpa only [hj] using triple_choices u v s w j

end Quintic14Triple

-- from e05/library/l01
namespace MixedStationary

abbrev Counts := ℕ × ℕ

def Fits (M N : Finset Counts) (L t : ℝ) : Prop :=
  (∀ p ∈ M, (p.1 : ℝ) + (p.2 : ℝ) * t < L) ∧
  (∀ q ∈ N, (q.1 : ℝ) + (q.2 : ℝ) * t < L * t)

def Local (M : Finset Counts) (v A B : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∃ p ∈ M,
    (A*s + B*t)^2 ≤ v * ((p.1 : ℝ)*s^2 + (4/3 : ℝ)*(p.2 : ℝ)*t^2)

theorem feasible_iff (M N : Finset Counts) (hM : M.Nonempty) (hN : N.Nonempty)
    (L : ℝ) :
    (∃ t : ℝ, 0 < t ∧ Fits M N L t) ↔
      (∀ p ∈ M, (p.1 : ℝ) < L) ∧
      (∀ q ∈ N, (q.2 : ℝ) < L) ∧
      ∀ p ∈ M, ∀ q ∈ N,
        (p.2 : ℝ)*(q.1 : ℝ) < (L-(p.1 : ℝ))*(L-(q.2 : ℝ)) := by
  constructor
  · rintro ⟨t, ht, h₀, h₁⟩
    have hd (q : Counts) (hq : q ∈ N) : 0 < L - (q.2 : ℝ) := by
      by_contra! hn
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn ht.le,
        h₁ q hq, (show 0 ≤ (q.1 : ℝ) by positivity)]
    refine ⟨?_, fun q hq => sub_pos.mp (hd q hq), ?_⟩
    · intro p hp
      linarith only [h₀ p hp, mul_nonneg (show 0 ≤ (p.2 : ℝ) by positivity) ht.le]
    · intro p hp q hq
      have ha : (p.2 : ℝ)*t < L-(p.1 : ℝ) := by linarith only [h₀ p hp]
      have hc : (q.1 : ℝ) ≤ (L-(q.2 : ℝ))*t := by nlinarith only [h₁ q hq]
      calc
        (p.2 : ℝ)*(q.1 : ℝ) ≤ (p.2 : ℝ)*((L-(q.2 : ℝ))*t) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = ((p.2 : ℝ)*t)*(L-(q.2 : ℝ)) := by ring
        _ < _ := mul_lt_mul_of_pos_right ha (hd q hq)
  · rintro ⟨_, hd, hpair⟩
    let l (q : Counts) : ℝ := (q.1 : ℝ)/(L-(q.2 : ℝ))
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image N l hN
    have hz : 0 ≤ l q := div_nonneg (by positivity) (sub_pos.mpr (hd q hq)).le
    have hi (p : Counts) (hp : p ∈ M) : (p.2 : ℝ)*l q < L-(p.1 : ℝ) := by
      dsimp only [l]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (sub_pos.mpr (hd q hq))).mpr (hpair p hp q hq)
    let e (p : Counts) : ℝ := (L-(p.1 : ℝ)-(p.2 : ℝ)*l q)/((p.2 : ℝ)+1)
    have he (p : Counts) (hp : p ∈ M) : 0 < e p :=
      div_pos (sub_pos.mpr (hi p hp)) (by positivity)
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image M e hM
    refine ⟨l q + e p, add_pos_of_nonneg_of_pos hz (he p hp), ?_, ?_⟩
    · intro s hs
      have bound : e p ≤ (L-(s.1 : ℝ)-(s.2 : ℝ)*l q)/((s.2 : ℝ)+1) := hmin s hs
      have margin := (le_div_iff₀ (show 0 < (s.2 : ℝ)+1 by positivity)).mp bound
      nlinarith only [margin, he p hp]
    · intro s hs
      have lo : (s.1 : ℝ)/(L-(s.2 : ℝ)) < l q + e p :=
        lt_of_le_of_lt (hmax s hs) (lt_add_of_pos_right _ (he p hp))
      have bound := (div_lt_iff₀ (sub_pos.mpr (hd s hs))).mp lo
      nlinarith only [bound]

theorem no_gap_of_local {M N : Finset Counts} {A B C D ρ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (eig : (ρ-A)*(ρ-D) = B*C)
    (row₀ : Local M 1 A B) (row₁ : Local N (3/4) C D) :
    ¬ ∃ t : ℝ, 0 < t ∧ Fits M N (ρ^2) t := by
  rintro ⟨t, ht, h₀, h₁⟩
  let z : ℝ := Real.sqrt (3*t/4)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z^2 = 3*t/4 := Real.sq_sqrt (by positivity)
  obtain ⟨p, hp, e₀⟩ := row₀ 1 z (by norm_num) hz.le
  obtain ⟨q, hq, e₁⟩ := row₁ 1 z (by norm_num) hz.le
  rw [hz2] at e₀ e₁
  have b₀ : (A + B*z)^2 < ρ^2 := by nlinarith only [e₀, h₀ p hp]
  have b₁ : (C + D*z)^2 < (ρ*z)^2 := by
    rw [mul_pow, hz2]
    nlinarith only [e₁, h₁ q hq]
  have unsq {x y : ℝ} (hy : 0 < y) (hxy : x^2 < y^2) : x < y := by
    by_contra! hn
    nlinarith only [hxy, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ x+y by linarith only [hn, hy])]
  have ha : B*z < ρ-A := by linarith only [unsq hρ b₀]
  have hc : C < (ρ-D)*z := by nlinarith only [unsq (mul_pos hρ hz) b₁]
  have hd : 0 < ρ-D := by
    by_contra! hn
    linarith only [hc, hC, mul_nonpos_of_nonpos_of_nonneg hn hz.le]
  exact (lt_irrefl (B*C)) (calc
    B*C ≤ B*((ρ-D)*z) := mul_le_mul_of_nonneg_left hc.le hB
    _ = (B*z)*(ρ-D) := by ring
    _ < (ρ-A)*(ρ-D) := mul_lt_mul_of_pos_right ha hd
    _ = B*C := eig)

end MixedStationary

-- from e05/library/l02
namespace CylinderCharge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def density (b : ι → ℝ) (x : Cube ι) : ℝ :=
  ∏ i, (1 + b i * sign (x i))

private theorem prod_mask [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    (∏ i, if i ∈ s then g i else 1) = ∏ i ∈ s, g i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then g i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

theorem density_character [DecidableEq ι] (b : ι → ℝ) (s : Finset ι) :
    average (fun x => density b x * character s x) = ∏ i ∈ s, b i := by
  classical
  have bit (i : ι) :
      (∑ a : Bool, (1 + b i * sign a) * (if i ∈ s then sign a else 1)) =
        2 * (if i ∈ s then b i else 1) := by
    by_cases h : i ∈ s <;> simp [sign, h] <;> ring
  have hs : (∑ x : Cube ι, density b x * character s x) =
      (2 : ℝ) ^ Fintype.card ι * ∏ i ∈ s, b i := by
    calc
      _ = ∑ x : Cube ι, ∏ i,
            ((1 + b i * sign (x i)) * (if i ∈ s then sign (x i) else 1)) := by
        simp only [density, character, Finset.prod_mul_distrib, prod_mask]
      _ = ∏ i, ∑ a : Bool,
            ((1 + b i * sign a) * (if i ∈ s then sign a else 1)) := by
        rw [Fintype.prod_sum]
      _ = _ := by simp only [bit, Finset.prod_mul_distrib, Finset.prod_const,
                              Finset.card_univ, prod_mask]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  rw [average, hs, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem avg_mix {α : Type*} [Fintype α] (w : κ → ℝ) (g : κ → α → ℝ) :
    average (fun x => ∑ k, w k * g k x) = ∑ k, w k * average (g k) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

theorem cover_moment [DecidableEq ι] (w : κ → ℝ) (b : κ → ι → ℝ)
    (cover : ∀ x, ∑ k, w k * density (b k) x = 1) (s : Finset ι) :
    (∑ k, w k * ∏ i ∈ s, b k i) = ∏ _i ∈ s, (0 : ℝ) := by
  classical
  have point (x : Cube ι) : (∑ k, w k * (density (b k) x * character s x)) =
      density (fun _ => 0) x * character s x := by
    simp only [← mul_assoc, ← Finset.sum_mul, cover]
    simp [density]
  calc
    _ = ∑ k, w k * average (fun x => density (b k) x * character s x) := by
      simp only [density_character]
    _ = average (fun x => ∑ k, w k * (density (b k) x * character s x)) :=
      (avg_mix w (fun k x => density (b k) x * character s x)).symm
    _ = average (fun x => density (fun _ => 0) x * character s x) := by
      simp only [point]
    _ = _ := density_character _ _

private theorem mixed (w : κ → ℝ) (b : κ → ι → ℝ) (u : κ → ℝ) (r : ι → ℝ) :
    (∑ k, w k * (u k * (∑ i, b k i * r i))) =
      ∑ i, (∑ k, w k * (u k * b k i)) * r i := by
  classical
  calc
    _ = ∑ k, ∑ i, (w k * (u k * b k i)) * r i := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ k, (w k * (u k * b k i)) * r i := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

theorem variance_charge [DecidableEq ι] (w u : κ → ℝ) (b : κ → ι → ℝ)
    (r : ι → ℝ) (τ : ℝ) (hτ : 0 < τ) (hw : ∀ k, 0 ≤ w k)
    (cover : ∀ x, ∑ k, w k * density (b k) x = 1)
    (budget : (∑ k, w k * u k ^ 2) ≤ τ) :
    (∑ i, (∑ k, w k * (u k * b k i)) * r i) ^ 2 ≤
      τ * ∑ i, (∑ k, w k * b k i ^ 2) * r i ^ 2 := by
  classical
  let L (k : κ) := ∑ i, b k i * r i
  let z := ∑ i, (∑ k, w k * (u k * b k i)) * r i
  let H := ∑ i, (∑ k, w k * b k i ^ 2) * r i ^ 2
  have orth (i j : ι) (hij : i ≠ j) : (∑ k, w k * (b k i * b k j)) = 0 := by
    simpa [hij] using cover_moment w b cover {i,j}
  have row (i : ι) : (∑ k, w k * (b k i * L k)) =
      (∑ k, w k * b k i ^ 2) * r i := by
    rw [show (∑ k, w k * (b k i * L k)) = _ from mixed w b (fun k => b k i) r,
        Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hji
      simp [orth i j hji.symm]
    · simp
  have l2 : (∑ k, w k * L k ^ 2) = H := by
    calc
      _ = ∑ i, (∑ k, w k * (L k * b k i)) * r i := by
        simpa only [pow_two] using mixed w b L r
      _ = ∑ i, (∑ k, w k * (b k i * L k)) * r i := by
        simp only [mul_comm (L _) (b _ _)]
      _ = H := by simp only [row, H, pow_two, mul_assoc]
  have cross : (∑ k, w k * (u k * L k)) = z := mixed w b u r
  have pos : 0 ≤ z^2 * (∑ k, w k * u k ^ 2) - (2*z*τ)*z + τ^2*H := by
    calc
      0 ≤ ∑ k, w k * (z*u k - τ*L k)^2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
      _ = ∑ k, ((z^2*(w k*u k^2) - (2*z*τ)*(w k*(u k*L k))) +
                τ^2*(w k*L k^2)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                       ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, cross, l2]
  change z^2 ≤ τ*H
  apply le_of_mul_le_mul_left (a := τ) _ hτ
  nlinarith only [pos, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr budget)]

end CylinderCharge

namespace CylinderCharge

noncomputable def supportMixOfCharge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (p : Finset ι → ℝ) (q c h : ι → ℝ) (τ : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hm : (∑ s, p s) = 1)
    (hs : ∀ s, p s ≠ 0 → fourierCoeff f s ≠ 0)
    (hin : ∀ i, q i = ∑ s : Finset ι, if i ∈ s then p s else 0)
    (keep : ∀ i, fourierCoeff f {i} ≠ 0 → c i = fourierCoeff f {i})
    (charge : ∀ r : ι → ℝ, (∑ i, c i * r i)^2 ≤ τ * ∑ i, h i * r i^2)
    (cap : ∀ i, fourierCoeff f {i} ≠ 0 → τ * h i ≤ q i) :
    FourierSupportMix f := by
  classical
  let a (i : ι) := fourierCoeff f {i}
  have hq (i : ι) : 0 ≤ q i := by
    rw [hin]
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact hp s
    · exact le_rfl
  have bound (r : ι → ℝ) : (∑ i, a i * r i)^2 ≤ ∑ i, q i * r i^2 := by
    let s (i : ι) := if a i = 0 then 0 else r i
    have rew : (∑ i, c i * s i) = ∑ i, a i * r i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : a i = 0
      · simp [s, ha]
      · have hc : c i = a i := keep i ha
        simp [s, ha, hc]
    have H := charge s
    rw [rew, Finset.mul_sum] at H
    refine H.trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases ha : a i = 0
    · simpa [s, ha] using mul_nonneg (hq i) (sq_nonneg (r i))
    · simpa only [s, if_neg ha, ← mul_assoc] using
        mul_le_mul_of_nonneg_right (cap i ha) (sq_nonneg (r i))
  let t (i : ι) := a i / q i
  have fac (i : ι) : a i = q i * t i := by
    by_cases hz : q i = 0
    · have H : a i ^ 2 ≤ q i := by
        simpa [pow_two, mul_ite, ite_mul] using
          bound (fun j => if j = i then 1 else 0)
      rw [hz] at H
      have hz2 := le_antisymm H (sq_nonneg (a i))
      rw [pow_two] at hz2
      have ha : a i = 0 := (mul_eq_zero.mp hz2).elim id id
      simp [ha, hz]
    · dsimp only [t]
      field_simp [hz] <;> ring
  have term (i : ι) : a i * t i = q i * t i^2 := by
    rw [fac i]
    ring
  have he := bound t
  simp only [term] at he
  refine { p := p, q := q, t := t, nonneg := hp, mass := hm,
           supported := hs, inclusion := hin, singleton_eq := fac, energy := ?_ }
  nlinarith only [he, sq_nonneg ((∑ i, q i * t i^2) - 1)]

end CylinderCharge

-- from e06/library/l00
namespace BlockWeight

private theorem coeff_perm {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (e : ι ≃ ι) (hf : ∀ x : Cube ι, f (fun i => x (e i)) = f x)
    (s : Finset ι) :
    fourierCoeff f (s.map e.toEmbedding) = fourierCoeff f s := by
  classical
  let E : Cube ι ≃ Cube ι :=
    { toFun := fun x i => x (e i)
      invFun := fun x i => x (e.symm i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  unfold fourierCoeff average
  congr 1
  calc
    _ = ∑ x : Cube ι, f (E x) * character s (E x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show f (E x) = f x from hf x]
      simp [character, E]
    _ = _ := E.sum_comp (fun x => f x * character s x)

private theorem avg_sq {G : Type*} [Fintype G] [Nonempty G] (v : G → ℝ) :
    (average v)^2 ≤ average (fun g => (v g)^2) := by
  classical
  let c : ℝ := Fintype.card G
  let m := average v
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have he : c * m = ∑ g, v g := by
    change c * (c⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hv : 0 ≤ ∑ g : G, ((v g)^2 - (2*m)*v g + m^2) := by
    apply Finset.sum_nonneg
    intro g _
    nlinarith only [sq_nonneg (v g - m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  change 0 ≤ (∑ g, (v g)^2) - (2*m)*(∑ g, v g) + c*m^2 at hv
  rw [← he] at hv
  change m^2 ≤ c⁻¹ * (∑ g, (v g)^2)
  apply le_of_mul_le_mul_left (a := c) _ hc
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  nlinarith only [hv]

private theorem avg_linear {ι G : Type*} [Fintype G]
    (s : Finset ι) (w : ι → ℝ) (u : ι → G → ℝ) :
    (∑ i ∈ s, w i * average (u i)) =
      average (fun g => ∑ i ∈ s, w i * u i g) := by
  classical
  unfold average
  calc
    _ = ∑ i ∈ s, (Fintype.card G : ℝ)⁻¹ * (∑ g, w i * u i g) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

theorem orbit_weight_reduction {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
    (f : Cube ι → ℝ) (e : G → (ι ≃ ι))
    (comp : ∀ g h i, e (g*h) i = e g (e h i))
    (hf : ∀ g (x : Cube ι), f (fun i => x (e g i)) = f x)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (D : ℝ)
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ D) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ g i, t (e g i) = t i) ∧
      (∑ i, |fourierCoeff f {i}| * t i) = (∑ i, |fourierCoeff f {i}| * r i) ∧
      ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, t i ^ 2) ≤ D := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let t (i : ι) := average (fun g : G => r (e g i))
  have hc : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'
  have same (g : G) (i : ι) : a (e g i) = a i := by
    simpa [a] using congrArg abs (coeff_perm f (e g) (hf g) {i})
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [t, average]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hr _)
  · intro h i
    let R : G ≃ G :=
      { toFun := fun g => g*h
        invFun := fun g => g*h⁻¹
        left_inv := fun g => by simp [mul_assoc]
        right_inv := fun g => by simp [mul_assoc] }
    dsimp only [t, average]
    congr 1
    calc
      _ = ∑ g : G, r (e (R g) i) := by simp only [R, Equiv.coe_fn_mk, comp]
      _ = _ := R.sum_comp (fun g : G => r (e g i))
  · change (∑ i, a i * average (fun g : G => r (e g i))) = ∑ i, a i * r i
    rw [avg_linear]
    have hg (g : G) : (∑ i, a i * r (e g i)) = ∑ i, a i * r i := by
      calc
        _ = ∑ i, a (e g i) * r (e g i) := by simp only [same]
        _ = _ := (e g).sum_comp (fun i => a i * r i)
    simp only [hg, average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro s hs
    have each (g : G) : (∑ i ∈ s, (r (e g i))^2) ≤ D := by
      have h := cost (s.map (e g).toEmbedding) (by rwa [coeff_perm f (e g) (hf g)])
      simpa using h
    calc
      _ ≤ ∑ i ∈ s, average (fun g : G => (r (e g i))^2) :=
        Finset.sum_le_sum fun i _ => avg_sq _
      _ = average (fun g : G => ∑ i ∈ s, (r (e g i))^2) := by
        simpa only [one_mul] using
          avg_linear s (fun _ => 1) (fun i (g : G) => (r (e g i))^2)
      _ ≤ (Fintype.card G : ℝ)⁻¹ * (∑ _g : G, D) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => each g) (by positivity)
      _ = D := by simp [← mul_assoc, hc]

end BlockWeight

-- from e06/library/l01
namespace BlockStride

def Period {α : Type*} (f : ℕ → α) (n s : ℕ) : Prop :=
  ∀ k, k + s < n → f (k + s) = f k

private theorem period_sub {α : Type*} {f : ℕ → α} {n a b : ℕ}
    (ha : Period f n a) (hb : Period f n b) (hab : a < b) (hn : a + b ≤ n) :
    Period f n (b - a) := by
  intro k hk
  by_cases h : k + b < n
  · have eq : k + (b - a) + a = k + b := by omega
    exact (ha (k + (b - a)) (by omega)).symm.trans (eq ▸ hb k h)
  · have h₁ := ha (k - a) (by omega)
    have h₂ := hb (k - a) (by omega)
    rw [show k - a + a = k by omega] at h₁
    rw [show k - a + b = k + (b - a) by omega] at h₂
    exact h₂.trans h₁.symm

private theorem common_period {α : Type*} {f : ℕ → α} {n : ℕ}
    (a b : ℕ) (ap : 0 < a) (bp : 0 < b) (hn : a + b ≤ n)
    (pa : Period f n a) (pb : Period f n b) :
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ d ∣ b ∧ Period f n d := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨d, hd, da, ds, pd⟩ := common_period a (b - a) ap (by omega)
      (by omega) pa (period_sub pa pb h hn)
    have hh := dvd_add ds da
    rw [show b - a + a = b by omega] at hh
    exact ⟨d, hd, da, hh, pd⟩
  · subst b
    exact ⟨a, ap, dvd_rfl, dvd_rfl, pa⟩
  · obtain ⟨d, hd, db, ds, pd⟩ := common_period b (a - b) bp (by omega)
      (by omega) pb (period_sub pb pa h (by omega))
    have hh := dvd_add ds db
    rw [show a - b + b = a by omega] at hh
    exact ⟨d, hd, hh, db, pd⟩
termination_by a + b
decreasing_by all_goals omega

theorem unit_period {α : Type*} {f : ℕ → α} {n a b : ℕ}
    (ap : 0 < a) (bp : 0 < b) (cop : a.Coprime b) (hn : a + b ≤ n)
    (pa : Period f n a) (pb : Period f n b) : Period f n 1 := by
  obtain ⟨d, _, ha, hb, hp⟩ := common_period a b ap bp hn pa pb
  have hd := Nat.dvd_gcd ha hb
  rw [show a.gcd b = 1 from cop] at hd
  simpa [Nat.dvd_one.mp hd] using hp

private theorem period_const {α : Type*} {f : ℕ → α} {n : ℕ}
    (h : Period f n 1) (k : ℕ) (hk : k < n) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h k hk).trans (ih (by omega))

def Flat (u : ℕ → ℕ → ℤ) (n m s : ℕ) : Prop :=
  ∀ x y, x + s < n → y + s < m →
    u (x + s) (y + s) - u x (y + s) = u (x + s) y - u x y

private theorem double_period {u : ℕ → ℕ → ℤ} {n m a b x y : ℕ}
    (ap : 0 < a) (bp : 0 < b) (cop : a.Coprime b) (hm : a + b ≤ m)
    (pa : Flat u n m a) (pb : Flat u n m b)
    (hx : x + a + b < n) (hy : y + 1 < m) :
    (u (x + a + b) (y + 1) - u (x + a + b) y) - (u (x + b) (y + 1) - u (x + b) y) =
      (u (x + a) (y + 1) - u (x + a) y) - (u x (y + 1) - u x y) := by
  let g (j : ℕ) := u (x + a + b) j - u (x + b) j - u (x + a) j + u x j
  have ha : Period g m a := by
    intro j hj
    have h₁ := pa (x + b) j (by omega) hj
    have h₂ := pa x j (by omega) hj
    rw [show x + b + a = x + a + b by omega] at h₁
    dsimp [g]
    omega
  have hb : Period g m b := by
    intro j hj
    have h₁ := pb (x + a) j hx hj
    have h₂ := pb x j (by omega) hj
    dsimp [g]
    omega
  have eq := unit_period ap bp cop hm ha hb y hy
  dsimp [g] at eq
  omega

private theorem zero_slope {v : ℕ → ℤ} {n a : ℕ} (hn : 3 * a < n)
    (bounded : ∀ k, k < n → -1 ≤ v k ∧ v k ≤ 1)
    (slope : Period (fun k => v (k + a) - v k) (n - a) 1) :
    Period v n a := by
  have c (k : ℕ) (hk : k + a < n) : v (k + a) - v k = v a - v 0 := by
    simpa using period_const slope k (by omega)
  have h₁ := c a (by omega)
  have h₂ := c (a + a) (by omega)
  have b₀ := bounded 0 (by omega)
  have b₃ := bounded (a + a + a) (by omega)
  intro k hk
  have h := c k hk
  omega

theorem three_stride {u : ℕ → ℕ → ℤ} {n m a b c : ℕ}
    (bits : ∀ (x y : ℕ) (_ : x < n) (_ : y < m), u x y = 0 ∨ u x y = 1)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c)
    (hn : a + b + c ≤ n) (ha : 3 * a < n) (hb : 3 * b < n)
    (mab : a + b ≤ m) (mac : a + c ≤ m) (mbc : b + c ≤ m)
    (pa : Flat u n m a) (pb : Flat u n m b) (pc : Flat u n m c) :
    Flat u n m 1 := by
  intro x y hx hy
  let v (k : ℕ) := u k (y + 1) - u k y
  have bounded (k : ℕ) (hk : k < n) : -1 ≤ v k ∧ v k ≤ 1 := by
    have h₁ := bits k (y + 1) hk hy
    have h₂ := bits k y hk (by omega)
    dsimp [v]
    omega
  have per {i j : ℕ} (ip : 0 < i) (jp : 0 < j) (cop : i.Coprime j)
      (hm : i + j ≤ m) (pi : Flat u n m i) (pj : Flat u n m j) :
      Period (fun k => v (k + i) - v k) (n - i) j := by
    intro k hk
    have h := double_period ip jp cop hm pi pj
      (x := k) (y := y) (by omega) hy
    dsimp [v]
    rw [show k + j + i = k + i + j by omega]
    exact h
  have va := zero_slope ha bounded (unit_period bp cp bc (by omega)
    (per ap bp ab mab pa pb) (per ap cp ac mac pa pc))
  have vb := zero_slope hb bounded (unit_period ap cp ac (by omega)
    (per bp ap ab.symm (by omega) pb pa) (per bp cp bc mbc pb pc))
  have eq := unit_period ap bp ab (by omega) va vb x hx
  dsimp [v] at eq
  omega

end BlockStride

-- from e07/library/l00
namespace HashCutBarrier

theorem minority_charge {α : Type*} [Fintype α] (p : α → ℤ)
    (mass : ∑ i, p i = 1) (A B : Finset α) (sub : A ⊆ B)
    (minor : ∑ i ∈ B, p i ≤ 0) :
    2 * |∑ i ∈ A, p i| ≤ (∑ i, p i ^ 2) - 1 := by
  classical
  have sqBound (z : ℤ) : z ≤ z ^ 2 := by
    have hz : 0 ≤ z * (z - 1) := by
      rcases le_or_gt z 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg h.le (by omega)
    nlinarith only [hz]
  have parts (g : α → ℤ) {s t : Finset α} (hs : s ⊆ t) :
      (∑ i ∈ t \ s, g i) + (∑ i ∈ s, g i) = ∑ i ∈ t, g i :=
    Finset.sum_sdiff hs
  have cut (s : Finset α) :
      1 - 2 * (∑ i ∈ s, p i) ≤ ∑ i, p i ^ 2 := by
    have hp : (∑ i ∈ Finset.univ \ s, p i) ≤ ∑ i ∈ Finset.univ \ s, p i ^ 2 :=
      Finset.sum_le_sum fun i _ => sqBound (p i)
    have hn : (∑ i ∈ s, -(p i)) ≤ ∑ i ∈ s, p i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sqBound (-(p i))]
    rw [Finset.sum_neg_distrib] at hn
    have hlin := parts p (Finset.subset_univ s)
    rw [mass] at hlin
    have hsq := parts (fun i => p i ^ 2) (Finset.subset_univ s)
    linarith only [hp, hn, hlin, hsq]
  by_cases h : 0 ≤ ∑ i ∈ A, p i
  · rw [abs_of_nonneg h]
    linarith only [cut (B \ A), parts p sub, minor]
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [cut A]

end HashCutBarrier

namespace GateLottery

open scoped Classical

noncomputable def curve {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * z ^ s.card

structure Lottery where
  I : Type
  A : Type
  [fi : Fintype I]
  [fa : Fintype A]
  w : A → ℝ
  nonneg : ∀ a, 0 ≤ w a
  mass : ∑ a, w a = 1
  bit : A → Cube I → Bool

attribute [instance] Lottery.fi Lottery.fa

def Realizes (d : ℕ) (H : ℝ → ℝ) : Prop :=
  ∃ L : Lottery,
    (∀ a, fourierDegree (fun x => sign (L.bit a x)) ≤ d) ∧
    ∀ z, H z = ∑ a, L.w a * curve (fun x => sign (L.bit a x)) z

private theorem masked {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    (∏ i, if i ∈ s then v i else 1) = ∏ i ∈ s, v i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then v i else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have ker (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) = if y = x then c else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have b (v : Bool) : 1 + sign v * sign v = 2 := by
            cases v <;> norm_num [sign]
          simp [b, c, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          have b (u v : Bool) (hu : u ≠ v) : 1 + sign u * sign v = 0 := by
            cases u <;> cases v <;> norm_num [sign] at *
          exact Finset.prod_eq_zero (Finset.mem_univ i) (b _ _ hi)
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι, (f y * character s y) * character s x := by
      simp only [fourierCoeff, average, c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = c⁻¹ * (f x * c) := by simp [ker, mul_ite]
    _ = _ := by field_simp [hc]

@[reducible] private noncomputable def cubeEnum {ι : Type*} [Fintype ι] :
    Fintype (Cube ι) := by
  classical
  exact inferInstance

attribute [local instance 2000] cubeEnum

private def rows {ι κ : Type*} : Cube (ι × κ) ≃ (ι → Cube κ) where
  toFun x i j := x (i,j)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private def wire {ι κ : Type*} (f : Cube ι → ℝ) (g : ι → Cube κ → Bool)
    (x : Cube (ι × κ)) : ℝ := f (fun i => g i (rows x i))

private theorem contract {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (w : ι → Cube κ → ℝ) :
    (∑ x : Cube (ι × κ), wire f g x * ∏ i, w i (rows x i)) =
      ∑ s : Finset ι, fourierCoeff f s * ∏ i,
        if i ∈ s then ∑ u, sign (g i u) * w i u else ∑ u, w i u := by
  classical
  have ch (s : Finset ι) (x : ι → Cube κ) :
      character s (fun i => g i (x i)) =
        ∏ i, if i ∈ s then sign (g i (x i)) else 1 :=
    (masked s _).symm
  calc
    _ = ∑ x : ι → Cube κ, f (fun i => g i (x i)) * ∏ i, w i (x i) :=
      rows.sum_comp _
    _ = ∑ x : ι → Cube κ, ∑ s : Finset ι,
        (fourierCoeff f s * character s (fun i => g i (x i))) * ∏ i, w i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul, inversion]
    _ = ∑ s : Finset ι, fourierCoeff f s * ∑ x : ι → Cube κ,
        ∏ i, ((if i ∈ s then sign (g i (x i)) else 1) * w i (x i)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.prod_mul_distrib, ch, mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      calc
        _ = ∏ i, ∑ u : Cube κ, (if i ∈ s then sign (g i u) else 1) * w i u := by
          rw [Fintype.prod_sum]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ s <;> simp [hi]

private def fiber {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (t : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter fun j => (i,j) ∈ t

private theorem count_mask {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    s.card = ∑ i : α, if i ∈ s then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem card_fibers {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Finset (ι × κ)) :
    t.card = ∑ i, (fiber t i).card := by
  rw [count_mask t, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [count_mask (fiber t i)]
  simp [fiber]

private theorem char_fibers {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character t x = ∏ i, character (fiber t i) (rows x i) := by
  unfold character
  rw [← masked t, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [← masked (fiber t i)]
  simp [fiber, rows]

private theorem unit_moment {κ : Type*} [Fintype κ] (s : Finset κ) :
    average (character s) = if s = ∅ then 1 else 0 := by
  classical
  have h : average (character s) = ∏ _j ∈ s, (0 : ℝ) := by
    simpa [CylinderCharge.density] using
      CylinderCharge.density_character (fun _ : κ => (0 : ℝ)) s
  rw [h, Finset.prod_const]
  by_cases hs : s = ∅
  · simp [hs]
  · have hn : s.card ≠ 0 := fun hh => hs (Finset.card_eq_zero.mp hh)
    simp [hs, hn]

private theorem coeff_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (t : Finset (ι × κ)) :
    fourierCoeff (wire f g) t = ∑ s : Finset ι, fourierCoeff f s * ∏ i,
      if i ∈ s then fourierCoeff (fun y => sign (g i y)) (fiber t i)
      else if fiber t i = ∅ then 1 else 0 := by
  classical
  let c := (Fintype.card (Cube κ) : ℝ)⁻¹
  let w (i : ι) (y : Cube κ) := c * character (fiber t i) y
  have normC : (Fintype.card (Cube (ι × κ)) : ℝ)⁻¹ = ∏ _i : ι, c := by
    rw [Fintype.card_congr (rows : Cube (ι × κ) ≃ (ι → Cube κ))]
    simp [c, Fintype.card_pi]
  have yes (i : ι) : (∑ y, sign (g i y) * w i y) =
      fourierCoeff (fun y => sign (g i y)) (fiber t i) := by
    simp only [w, c, fourierCoeff, average, Finset.mul_sum, mul_left_comm]
  have no (i : ι) : (∑ y, w i y) = if fiber t i = ∅ then 1 else 0 := by
    simpa only [w, c, average, Finset.mul_sum] using unit_moment (fiber t i)
  calc
    _ = ∑ x : Cube (ι × κ), wire f g x * ∏ i, w i (rows x i) := by
      unfold fourierCoeff average
      rw [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro x _
      rw [normC, char_fibers]
      simp only [w, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [contract f g w]
      simp only [yes, no]

private theorem card_bound {ι : Type*} [Fintype ι] {f : Cube ι → ℝ}
    {s : Finset ι} (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

private theorem degree_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) {d e : ℕ}
    (hf : fourierDegree f ≤ d) (hg : ∀ i, fourierDegree (fun y => sign (g i y)) ≤ e) :
    fourierDegree (wire f g) ≤ d * e := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro t ht
  have hne := (Finset.mem_filter.mp ht).2
  by_contra! large
  apply hne
  rw [coeff_wire]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : fourierCoeff f s = 0
  · simp [hs]
  · by_contra hn
    have hp := (mul_ne_zero_iff.mp hn).2
    have each (i : ι) : (fiber t i).card ≤ if i ∈ s then e else 0 := by
      have nz : (if i ∈ s then fourierCoeff (fun y => sign (g i y)) (fiber t i)
          else if fiber t i = ∅ then 1 else 0) ≠ 0 := by
        intro hz
        exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      by_cases hi : i ∈ s
      · rw [if_pos hi] at nz ⊢
        exact (card_bound nz).trans (hg i)
      · rw [if_neg hi] at nz ⊢
        by_cases he : fiber t i = ∅ <;> simp_all
    exact (not_le_of_gt large) (calc
      t.card = ∑ i, (fiber t i).card := card_fibers t
      _ ≤ ∑ i, if i ∈ s then e else 0 := Finset.sum_le_sum fun i _ => each i
      _ = s.card * e := by rw [← Finset.sum_filter]; simp
      _ ≤ d * e := Nat.mul_le_mul_right _ ((card_bound hs).trans hf))

private noncomputable def tilt {ι : Type*} [Fintype ι] (z : ℝ) (x : Cube ι) : ℝ :=
  ∏ i, ((1 + z * sign (x i)) / 2)

private theorem tilt_mass {ι : Type*} [Fintype ι] (z : ℝ) :
    (∑ x : Cube ι, tilt z x) = 1 := by
  classical
  have bit : (∑ b : Bool, (1 + z * sign b) / 2) = 1 := by
    simp [sign] <;> ring
  calc
    _ = ∏ _i : ι, ∑ b : Bool, (1 + z * sign b) / 2 := by
      unfold tilt
      rw [Fintype.prod_sum]
    _ = _ := by simp only [bit, Finset.prod_const_one]

private theorem tilt_curve {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    (∑ x : Cube ι, f x * tilt z x) = curve f z := by
  classical
  have bit₀ : (∑ b : Bool, (1 + z * sign b) / 2) = 1 := by
    simp [sign] <;> ring
  have bit₁ : (∑ b : Bool, sign b * ((1 + z * sign b) / 2)) = z := by
    simp [sign] <;> ring
  have one (s : Finset ι) : (∑ x : Cube ι, character s x * tilt z x) = z ^ s.card := by
    calc
      _ = ∑ x : Cube ι, ∏ i, ((if i ∈ s then sign (x i) else 1) *
          ((1 + z * sign (x i)) / 2)) := by
        simp only [tilt, character, Finset.prod_mul_distrib, masked]
      _ = ∏ i, ∑ b : Bool, ((if i ∈ s then sign b else 1) * ((1 + z * sign b) / 2)) := by
        rw [Fintype.prod_sum]
      _ = ∏ i, if i ∈ s then z else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simpa only [if_pos hi] using bit₁
        · simpa only [if_neg hi, one_mul] using bit₀
      _ = _ := by rw [masked]; simp
  calc
    _ = ∑ x : Cube ι, ∑ s : Finset ι, fourierCoeff f s * (character s x * tilt z x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← inversion f x, Finset.sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, one, curve]

private theorem curve_wire {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (g : ι → Cube κ → Bool) (z : ℝ) :
    curve (wire f g) z = ∑ s : Finset ι, fourierCoeff f s *
      ∏ i ∈ s, curve (fun y => sign (g i y)) z := by
  classical
  calc
    _ = ∑ x : Cube (ι × κ), wire f g x * ∏ i, tilt z (rows x i) := by
      rw [← tilt_curve]
      simp only [tilt, Fintype.prod_prod_type, rows, Equiv.coe_fn_mk]
    _ = _ := by
      rw [contract f g (fun _ y => tilt z y)]
      simp only [tilt_mass, tilt_curve, masked]

theorem realizes_comp {d e : ℕ} {H G : ℝ → ℝ}
    (hH : Realizes d H) (hG : Realizes e G) :
    Realizes (d * e) (fun z => H (G z)) := by
  classical
  obtain ⟨L, hL, HL⟩ := hH
  obtain ⟨K, hK, HK⟩ := hG
  let wt (b : L.I → K.A) := ∏ i, K.w (b i)
  have wt_mass : ∑ b, wt b = 1 := by
    dsimp only [wt]
    rw [← Fintype.prod_sum]
    simp [K.mass]
  let M : Lottery := {
    I := L.I × K.I
    A := L.A × (L.I → K.A)
    w := fun p => L.w p.1 * wt p.2
    nonneg := fun p => mul_nonneg (L.nonneg _) (Finset.prod_nonneg fun i _ => K.nonneg _)
    mass := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, wt_mass, mul_one, L.mass]
    bit := fun p x => L.bit p.1 (fun i => K.bit (p.2 i) (rows x i)) }
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨a,b⟩
    exact degree_wire (fun x => sign (L.bit a x)) (fun i => K.bit (b i))
      (hL a) (fun i => hK (b i))
  · intro z
    let v (k : K.A) := curve (fun y => sign (K.bit k y)) z
    have independent (s : Finset L.I) :
        (∑ b : L.I → K.A, wt b * ∏ i ∈ s, v (b i)) = (G z)^s.card := by
      calc
        _ = ∑ b : L.I → K.A, ∏ i, (K.w (b i) * (if i ∈ s then v (b i) else 1)) := by
          simp only [wt, Finset.prod_mul_distrib, masked]
        _ = ∏ i, ∑ k : K.A, K.w k * (if i ∈ s then v k else 1) := by
          rw [Fintype.prod_sum]
        _ = ∏ i, if i ∈ s then G z else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · simp only [if_pos hi]
            exact (HK z).symm
          · simp [hi, K.mass]
        _ = _ := by rw [masked]; simp
    change H (G z) = ∑ p : L.A × (L.I → K.A), (L.w p.1 * wt p.2) *
      curve (wire (fun x => sign (L.bit p.1 x)) (fun i => K.bit (p.2 i))) z
    rw [HL (G z), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    symm
    simp only [curve_wire, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold curve
    apply Finset.sum_congr rfl
    intro s _
    have h := congrArg (fun r : ℝ => fourierCoeff (fun x => sign (L.bit a x)) s * r)
      (independent s)
    simpa only [v, Finset.mul_sum, mul_left_comm, curve] using h

private theorem deriv_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (u : ι → ℝ) (x : ℝ) (h : ∀ i, HasDerivAt (g i) (u i) x) :
    HasDerivAt (fun z => ∑ i ∈ s, g i z) (∑ i ∈ s, u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasDerivAt_const x (0 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hh := (h i).add ih
    first
    | exact hh
    | convert hh using 1 <;> rfl
    | simpa only [Pi.add_def] using hh

private theorem ones {ι : Type*} [Fintype ι] (a : Finset ι → ℝ) :
    (∑ s : Finset ι, if s.card = 1 then a s else 0) = ∑ i, a {i} := by
  classical
  have term (s : Finset ι) :
      (if s.card = 1 then a s else 0) = ∑ i : ι, if s = {i} then a s else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have h (i : ι) : s ≠ {i} := by rintro rfl; simp at hs
      simp [hs, h]
  simp only [term]
  rw [Finset.sum_comm]
  simp

theorem curve_hasDerivAt_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) :
    HasDerivAt (curve f) (singletonSum f) 0 := by
  classical
  have one (s : Finset ι) : HasDerivAt (fun z : ℝ => fourierCoeff f s * z^s.card)
      (if s.card = 1 then fourierCoeff f s else 0) 0 := by
    have h := (hasDerivAt_pow s.card (0 : ℝ)).const_mul (fourierCoeff f s)
    by_cases hz : s.card = 0
    · simpa [hz] using h
    by_cases hn : s.card = 1
    · simpa [hn] using h
    have hp : s.card - 1 ≠ 0 := by omega
    simpa [hp, hn] using h
  unfold curve singletonSum
  rw [← ones (fourierCoeff f)]
  exact deriv_sum Finset.univ _ _ 0 one

private theorem reindex_bound {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ n : ℕ, ∀ g : Cube (Fin n) → ℝ, IsBoolean g →
      singletonSum g ≤ B * Real.sqrt (fourierDegree g))
    {ι : Type} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ B * Real.sqrt (fourierDegree f) := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let E : Cube (Fin n) ≃ Cube ι := {
    toFun := fun x i => x (e i)
    invFun := fun x j => x (e.symm j)
    left_inv := fun x => by funext j; simp
    right_inv := fun x => by funext i; simp }
  let g : Cube (Fin n) → ℝ := fun x => f (E x)
  have coeff (s : Finset ι) : fourierCoeff g (s.map e.toEmbedding) = fourierCoeff f s := by
    unfold fourierCoeff average
    rw [Fintype.card_congr E]
    congr 1
    calc
      _ = ∑ x : Cube (Fin n), f (E x) * character s (E x) := by
        simp [g, E, character]
      _ = _ := E.sum_comp (fun x => f x * character s x)
  have hd : fourierDegree g ≤ fourierDegree f := by
    unfold fourierDegree g
    apply Finset.sup_le
    intro t ht
    have hg : fourierCoeff g t ≠ 0 := (Finset.mem_filter.mp ht).2
    have back : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
      ext j
      simp
    have h := coeff (t.map e.symm.toEmbedding)
    rw [back] at h
    have hb : (t.map e.symm.toEmbedding).card ≤ fourierDegree f :=
      card_bound (f := f) (s := t.map e.symm.toEmbedding) (h ▸ hg)
    rw [Finset.card_map] at hb
    change t.card ≤ fourierDegree f
    exact hb
  have hs : singletonSum f = singletonSum g := by
    calc
      _ = ∑ i : ι, fourierCoeff g {e i} := by
        apply Finset.sum_congr rfl
        intro i _
        simpa using (coeff {i}).symm
      _ = _ := e.sum_comp (fun j => fourierCoeff g {j})
  rw [hs]
  exact (bound n g (fun x => hf (E x))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hd)) hB)

theorem lottery_bound_of_P (hP : P) :
    ∃ B : ℝ, ∀ {d : ℕ} {H : ℝ → ℝ}, Realizes d H → deriv H 0 ≤ B * Real.sqrt d := by
  classical
  obtain ⟨C, hC⟩ := hP
  refine ⟨|C|, ?_⟩
  intro d H h
  obtain ⟨L, hd, he⟩ := h
  let f (a : L.A) (x : Cube L.I) := sign (L.bit a x)
  have each (a : L.A) : singletonSum (f a) ≤ |C| * Real.sqrt d := by
    have hf : IsBoolean (f a) := by
      intro x
      cases h : L.bit a x <;> simp [f, h, sign]
    apply (reindex_bound (abs_nonneg C) (fun n g hg => (hC n g hg).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))) (f a) hf).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hd a)) (abs_nonneg _)
  have eqH : H = fun z => ∑ a, L.w a * curve (f a) z := funext he
  have dh : HasDerivAt H (∑ a, L.w a * singletonSum (f a)) 0 := by
    rw [eqH]
    exact deriv_sum Finset.univ _ _ 0 fun a => (curve_hasDerivAt_zero (f a)).const_mul (L.w a)
  rw [dh.deriv]
  calc
    _ ≤ ∑ a, L.w a * (|C| * Real.sqrt d) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (each a) (L.nonneg a)
    _ = _ := by rw [← Finset.sum_mul, L.mass, one_mul]

theorem affine_seed (t : ℝ) (ht : |t| ≤ 1) :
    Realizes 1 (fun z => t + (1-|t|)*z) := by
  classical
  let L : Lottery := {
    I := Unit
    A := Bool
    w := fun a => if a then |t| else 1-|t|
    nonneg := by intro a; cases a; exact sub_nonneg.mpr ht; exact abs_nonneg _
    mass := by simp [Fintype.sum_bool] <;> ring
    bit := fun a x => if a then decide (t < 0) else x () }
  let E : Bool ≃ Cube Unit := {
    toFun := fun b _ => b
    invFun := fun x => x ()
    left_inv := fun _ => rfl
    right_inv := fun x => by funext i; cases i; rfl }
  have basis (b : Cube Unit → Bool) (z : ℝ) :
      curve (fun x => sign (b x)) z =
        ∑ u : Bool, sign (b (fun _ => u)) * ((1 + z*sign u)/2) := by
    rw [← tilt_curve]
    symm
    calc
      _ = ∑ u : Bool, (fun x : Cube Unit => sign (b x) * tilt z x) (E u) := by
        simp [E, tilt]
      _ = _ := by
        have h := E.sum_comp (fun x : Cube Unit => sign (b x) * tilt z x)
        first
        | exact h
        | convert h using 1 <;> exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  refine ⟨L, ?_, ?_⟩
  · intro a
    change fourierDegree (fun x : Cube Unit => sign (if a then decide (t < 0) else x ())) ≤ 1
    unfold fourierDegree
    apply Finset.sup_le
    intro s _
    simpa using Finset.card_le_univ s
  · intro z
    change t + (1-|t|)*z = ∑ a : Bool, (if a then |t| else 1-|t|) *
      curve (fun x : Cube Unit => sign (if a then decide (t < 0) else x ())) z
    simp only [basis, Fintype.sum_bool]
    by_cases hn : t < 0
    · simp [sign, hn, abs_of_neg hn] <;> ring
    · simp [sign, hn, abs_of_nonneg (le_of_not_gt hn)] <;> ring

/-- Only the mean curve must have the supercritical fixed point. Each gate
in the lottery must be Boolean and satisfy the degree cap individually. -/
theorem notP_of_lottery_fixed_point {d : ℕ} {H : ℝ → ℝ} {t v : ℝ}
    (hH : Realizes d H) (ht : |t| < 1) (hf : H t = t)
    (hv : HasDerivAt H v t) (gap : (d : ℝ) < v*v) : ¬ P := by
  intro hP
  obtain ⟨B, hB⟩ := lottery_bound_of_P hP
  let a := 1-|t|
  have ha : 0 < a := sub_pos.mpr ht
  have outer : HasDerivAt H v (H t) := by rwa [hf]
  have double : HasDerivAt (fun z => H (H z)) (v*v) t := outer.comp t hv
  have chain (k : ℕ) : ∃ G : ℝ → ℝ, Realizes ((d*d)^k) G ∧ G 0 = t ∧
      HasDerivAt G (a * (v*v)^k) 0 := by
    induction k with
    | zero =>
      refine ⟨fun z => t + a*z, by simpa [a] using affine_seed t ht.le, by simp, ?_⟩
      have hm : HasDerivAt (fun z : ℝ => a*z) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      first
      | simpa using hm
      | simp only [pow_zero, mul_one]
        have hh := (hasDerivAt_const (0 : ℝ) t).add hm
        rw [zero_add] at hh
        exact hh
    | succ k ih =>
      obtain ⟨G, hG, G0, G'⟩ := ih
      refine ⟨fun z => H (H (G z)), ?_, by simp [G0, hf], ?_⟩
      · simpa only [pow_succ, Nat.mul_comm ((d*d)^k) (d*d)] using
          realizes_comp (realizes_comp hH hH) hG
      · have atG : HasDerivAt (fun z => H (H z)) (v*v) (G 0) := by rwa [G0]
        simpa only [Function.comp_def, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
          atG.comp 0 G'
  have bound (k : ℕ) : a * (v*v)^k ≤ B * (d : ℝ)^k := by
    obtain ⟨G, hG, _, G'⟩ := chain k
    have b := hB hG
    have sqr : (((d*d)^k : ℕ) : ℝ) = ((d : ℝ)^k)^2 := by
      push_cast
      rw [mul_pow]
      ring
    rwa [G'.deriv, sqr, Real.sqrt_sq (by positivity)] at b
  by_cases hd : d = 0
  · subst d
    have b := bound 1
    simp only [pow_one, Nat.cast_zero, mul_zero] at b gap
    exact (not_le_of_gt (mul_pos ha gap)) b
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    let r := (v*v)/(d : ℝ)
    have hr : 1 < r := (one_lt_div hd').mpr gap
    have lin (k : ℕ) : 1 + (k : ℝ)*(r-1) ≤ r^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ r by linarith),
          mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (sq_nonneg (r-1))]
    obtain ⟨k, hk⟩ := exists_nat_gt ((B/a)/(r-1))
    have low := (div_lt_iff₀ (sub_pos.mpr hr)).mp hk
    have big : B/a < r^k := by linarith only [low, lin k]
    have cap : a * r^k ≤ B := by
      dsimp only [r]
      rw [div_pow, ← mul_div_assoc]
      exact (div_le_iff₀ (pow_pos hd' k)).mpr (bound k)
    exact (not_lt_of_ge cap) (by simpa only [mul_comm] using (div_lt_iff₀ ha).mp big)

private def antipode {ι : Type*} : Cube ι ≃ Cube ι where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; change !(!(x i)) = x i; cases x i <;> rfl
  right_inv x := by funext i; change !(!(x i)) = x i; cases x i <;> rfl

private theorem reflected_coeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => -f (antipode x)) s =
      -((-1 : ℝ)^s.card) * fourierCoeff f s := by
  classical
  have ch (x : Cube ι) : character s (antipode x) =
      (-1 : ℝ)^s.card * character s x := by
    have bit (b : Bool) : sign (!b) = (-1 : ℝ) * sign b := by
      cases b <;> norm_num [sign]
    change (∏ i ∈ s, sign (!(x i))) = _
    simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, character]
  have tr : (∑ x : Cube ι, -f (antipode x) * character s x) =
      -((-1 : ℝ)^s.card) * ∑ x : Cube ι, f x * character s x := by
    calc
      _ = ∑ x : Cube ι, -f (antipode (antipode x)) * character s (antipode x) :=
        ((antipode : Cube ι ≃ Cube ι).sum_comp
          (fun x => -f (antipode x) * character s x)).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have hh : antipode (antipode x) = x := (antipode : Cube ι ≃ Cube ι).left_inv x
        rw [hh, ch]
        ring
  unfold fourierCoeff average
  rw [tr]
  ring

/-- Any single finite violation of the constant-one bound refutes `P`,
with no balance assumption and no parity restriction on the degree. -/
theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  constructor
  · intro hP n f hf
    let R : Cube (Fin n) → ℝ := fun x => -f (antipode x)
    have coeff (s : Finset (Fin n)) : fourierCoeff R s =
        -((-1 : ℝ)^s.card) * fourierCoeff f s := reflected_coeff f s
    have rd : fourierDegree R ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.sup_le
      intro s hs
      change s.card ≤ fourierDegree f
      apply card_bound
      intro hz
      exact (Finset.mem_filter.mp hs).2 (by simp [coeff, hz])
    have rs : singletonSum R = singletonSum f := by simp [singletonSum, coeff]
    have rz : curve R 0 = -curve f 0 := by
      unfold curve
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 0 <;> simp [coeff, h]
    let Q (a : Bool) : Cube (Fin n) → ℝ := if a then R else f
    have hQ (a : Bool) : IsBoolean (Q a) := by
      intro x
      cases a
      · exact hf x
      · change -f (antipode x) = -1 ∨ -f (antipode x) = 1
        rcases hf (antipode x) with h | h <;> norm_num [h]
    let L : Lottery := {
      I := Fin n
      A := Bool
      w := fun _ => 1/2
      nonneg := fun _ => by norm_num
      mass := by norm_num [Fintype.sum_bool]
      bit := fun a x => decide (Q a x = -1) }
    have repr (a : Bool) : (fun x => sign (L.bit a x)) = Q a := by
      funext x
      change sign (decide (Q a x = -1)) = Q a x
      rcases hQ a x with h | h <;> norm_num [sign, h]
    let H (z : ℝ) := (1/2 : ℝ)*curve f z + (1/2 : ℝ)*curve R z
    have hH : Realizes (fourierDegree f) H := by
      refine ⟨L, ?_, ?_⟩
      · intro a
        rw [repr a]
        cases a
        · exact le_rfl
        · exact rd
      · intro z
        change H z = ∑ a : Bool, (1/2 : ℝ) * curve (fun x => sign (L.bit a x)) z
        simp only [repr, Fintype.sum_bool]
        simp [H, Q, add_comm]
    have fix : H 0 = 0 := by
      dsimp only [H]
      rw [rz]
      ring
    have slope : HasDerivAt H (singletonSum f) 0 := by
      have h := ((curve_hasDerivAt_zero f).const_mul (1/2 : ℝ)).add
        ((curve_hasDerivAt_zero R).const_mul (1/2 : ℝ))
      rw [rs] at h
      have eq : (1/2 : ℝ)*singletonSum f + (1/2 : ℝ)*singletonSum f = singletonSum f := by ring
      rw [eq] at h
      first
      | exact h
      | convert h using 1 <;> rfl
    by_contra! large
    have gap : (fourierDegree f : ℝ) < singletonSum f * singletonSum f := by
      have hn : 0 ≤ (fourierDegree f : ℝ) := by positivity
      have hs := Real.sqrt_nonneg (fourierDegree f : ℝ)
      have hp : 0 < singletonSum f + Real.sqrt (fourierDegree f) := by linarith
      nlinarith only [Real.sq_sqrt hn, mul_pos (sub_pos.mpr large) hp]
    exact (notP_of_lottery_fixed_point hH (by norm_num : |(0 : ℝ)| < 1) fix slope gap) hP
  · intro h
    exact ⟨1, fun n f hf => by simpa only [one_mul] using h n f hf⟩

end GateLottery



end Problem
