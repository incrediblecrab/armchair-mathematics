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

namespace BiasJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def jet (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    fourierCoeff f (s ∪ u) * ∏ i ∈ u, b i

noncomputable def weight (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, (1 - (b i)^2)

private noncomputable def tile (b : ι → ℝ) (s : Finset ι) (x : Cube ι) : ℝ :=
  character s x * ∏ i ∈ Finset.univ \ s, (1 + b i * sign (x i))

private theorem coeff_with (f : Cube ι → ℝ) (s : Finset ι) (I : Fintype (Cube ι)) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun J : Fintype (Cube ι) =>
    @average (Cube ι) J (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem transpose_sum {α β : Type*} [Fintype α] (c : ℝ) (U : Finset β)
    (v : β → α → ℝ) (w : β → ℝ) :
    (∑ u ∈ U, (c * ∑ x, v u x) * w u) =
      c * ∑ x, ∑ u ∈ U, v u x * w u := by
  calc
    _ = ∑ u ∈ U, c * ∑ x, v u x * w u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_mul, mul_assoc]
    _ = c * ∑ u ∈ U, ∑ x, v u x * w u := (Finset.mul_sum ..).symm
    _ = _ := congrArg (fun z : ℝ => c*z) Finset.sum_comm

set_option maxHeartbeats 1500000 in
private theorem jet_raw (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) :
    jet f b s = (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, f x * tile b s x := by
  classical
  have row (x : Cube ι) :
      f x * tile b s x =
        ∑ u ∈ (Finset.univ \ s).powerset,
          (f x * character (s ∪ u) x) * ∏ i ∈ u, b i := by
    unfold tile
    rw [Finset.prod_one_add]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hd : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro i his hiu
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hu) hiu)).2 his
    simp only [character, Finset.prod_union hd, Finset.prod_mul_distrib]
    ring
  have h (t : Finset ι) : fourierCoeff f t =
      (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x : Cube ι, f x * character t x :=
    coeff_with f t (inferInstance : Fintype (Cube ι))
  simp only [jet, h, row]
  exact transpose_sum _ _ (fun u x => f x * character (s ∪ u) x)
    (fun u => ∏ i ∈ u, b i)

private theorem kernel (b : ι → ℝ) (x y : Cube ι) :
    (∑ s : Finset ι, weight b s * (tile b s x * tile b s y)) =
      if y = x then (Fintype.card (Cube ι) : ℝ) * CylinderCharge.density b x
      else 0 := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, ((1 - (b i)^2) * sign (x i) * sign (y i) +
          (1 + b i * sign (x i)) * (1 + b i * sign (y i))) := by
      rw [Finset.prod_add, hp]
      apply Finset.sum_congr rfl
      intro s _
      simp only [weight, tile, character, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      by_cases h : y = x
      · subst y
        rw [if_pos rfl]
        have bit (i : ι) :
            (1 - (b i)^2) * sign (x i) * sign (x i) +
              (1 + b i * sign (x i)) * (1 + b i * sign (x i)) =
              2 * (1 + b i * sign (x i)) := by
          cases e : x i <;> simp [sign, e] <;> ring
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          CylinderCharge.density]
        have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
          simp [Cube, Fintype.card_pi]
        rw [hc]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! he
          exact h (funext he)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases ex : x i <;> cases ey : y i <;>
          simp [ex, ey] at hi <;> simp [sign, ex, ey] <;> ring

theorem polarized_energy (f g : Cube ι → ℝ) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s * jet g b s)) =
      average (fun x => f x * g x * CylinderCharge.density b x) := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have expand (s : Finset ι) :
      weight b s * ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) =
      ∑ x, ∑ y, (f x * g y) * (weight b s * (tile b s x * tile b s y)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have diag :
      (∑ s : Finset ι, weight b s *
        ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y)) =
      c * ∑ x, f x * g x * CylinderCharge.density b x := by
    calc
      _ = ∑ s : Finset ι, ∑ x, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_congr rfl (fun s _ => expand s)
      _ = ∑ x, ∑ s : Finset ι, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_comm
      _ = ∑ x, ∑ y, (f x * g y) *
            ∑ s : Finset ι, weight b s * (tile b s x * tile b s y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ x, (f x * g x) * (c * CylinderCharge.density b x) := by
        simp [kernel, mul_ite, c]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  calc
    _ = c⁻¹ ^ 2 * ∑ s : Finset ι, weight b s *
          ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [jet_raw, c]
      ring
    _ = _ := by
      rw [diag]
      change c⁻¹ ^ 2 * (c * _) = c⁻¹ * _
      rw [pow_two, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

theorem boolean_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s)^2) = 1 := by
  have hs (x : Cube ι) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  calc
    _ = average (CylinderCharge.density b) := by
      simpa only [pow_two, hs, one_mul] using polarized_energy f f b
    _ = 1 := by
      simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)

theorem mass_sq (f : Cube ι → ℝ) (hf : IsBoolean f) :
    (∑ s : Finset ι, (fourierCoeff f s)^2) = 1 := by
  classical
  have origin (s : Finset ι) : jet f (fun _ => 0) s = fourierCoeff f s := by
    unfold jet
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro u hu hn
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      rw [Finset.prod_eq_zero hi (by rfl : (0 : ℝ) = 0), mul_zero]
    · simp
  simpa [weight, origin] using boolean_energy f hf (fun _ => 0)

noncomputable def layer (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    if u.card = k then fourierCoeff f (s ∪ u) * ∏ i ∈ u, r i else 0

private noncomputable def jp (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) :
    Polynomial ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    Polynomial.monomial u.card (fourierCoeff f (s ∪ u) * ∏ i ∈ u, r i)

private noncomputable def wp (r : ι → ℝ) (s : Finset ι) : Polynomial ℝ :=
  ∏ i ∈ s, (1 - Polynomial.monomial 2 ((r i)^2))

private theorem jeval (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (t : ℝ) :
    Polynomial.evalRingHom t (jp f r s) = jet f (fun i => t * r i) s := by
  unfold jp jet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change Polynomial.eval t (Polynomial.monomial u.card _) = _
  rw [Polynomial.eval_monomial, Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  ring

private theorem weval (r : ι → ℝ) (s : Finset ι) (t : ℝ) :
    Polynomial.evalRingHom t (wp r s) = weight (fun i => t * r i) s := by
  unfold wp weight
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, map_one]
  change 1 - Polynomial.eval t (Polynomial.monomial 2 _) = _
  rw [Polynomial.eval_monomial]
  ring

private theorem csum {α : Type*} (U : Finset α) (v : α → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ U, v i).coeff k = ∑ i ∈ U, (v i).coeff k := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change (v i).coeff k + (∑ j ∈ s, v j).coeff k = _
    rw [ih]

private theorem cmono (a k : ℕ) (z : ℝ) :
    (Polynomial.monomial a z).coeff k = if a = k then z else 0 := by
  rw [Polynomial.coeff_monomial]
  by_cases h : a = k
  · subst k
    simp
  · first
    | solve | simp [Finsupp.single_apply, h, Ne.symm h]
    | rw [if_neg h]; exact Finsupp.single_eq_of_ne h
    | rw [if_neg h]; exact Finsupp.single_eq_of_ne (Ne.symm h)
    | split_ifs <;> simp_all

private theorem jcoeff (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (jp f r s).coeff k = layer f r s k := by
  unfold jp layer
  rw [csum]
  exact Finset.sum_congr rfl fun u _ => cmono u.card k _

private theorem layer_zero (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) :
    layer f r s 0 = fourierCoeff f s := by
  classical
  simp [layer]

theorem layer_one_empty (f : Cube ι → ℝ) (r : ι → ℝ) :
    layer f r ∅ 1 = ∑ i, fourierCoeff f {i} * r i := by
  classical
  have hp : (Finset.univ \ (∅ : Finset ι)).powerset = Finset.univ := by ext; simp
  unfold layer
  rw [hp]
  have row (u : Finset ι) :
      (if u.card = 1 then fourierCoeff f (∅ ∪ u) * ∏ i ∈ u, r i else 0) =
      ∑ i : ι, if u = {i} then fourierCoeff f {i} * r i else 0 := by
    by_cases h : u.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp
    · have hn (i : ι) : u ≠ {i} := fun e => h (by simp [e])
      simp [h, hn]
  simp only [row]
  rw [Finset.sum_comm]
  simp

private theorem mzero (p q : Polynomial ℝ) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

private theorem mone (p q : Polynomial ℝ) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  calc
    _ = ∑ a ∈ ({(0,1),(1,0)} : Finset (ℕ × ℕ)), p.coeff a.1 * q.coeff a.2 :=
      Finset.sum_congr (by decide) (fun _ _ => rfl)
    _ = _ := by simp

private theorem mtwo (p q : Polynomial ℝ) :
    (p*q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  calc
    _ = ∑ a ∈ ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)), p.coeff a.1 * q.coeff a.2 :=
      Finset.sum_congr (by decide) (fun _ _ => rfl)
    _ = _ := by simp <;> ring

private theorem cone (k : ℕ) :
    (1 : Polynomial ℝ).coeff k = if 0 = k then 1 else 0 := by
  change (Polynomial.monomial 0 (1 : ℝ)).coeff k = _
  exact cmono 0 k 1

private theorem csub (p q : Polynomial ℝ) (k : ℕ) :
    (p-q).coeff k = p.coeff k - q.coeff k := by first | rfl | simp

private theorem wcoeff (r : ι → ℝ) (s : Finset ι) :
    (wp r s).coeff 0 = 1 ∧ (wp r s).coeff 1 = 0 ∧
      (wp r s).coeff 2 = -(∑ i ∈ s, (r i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [wp, Finset.prod_empty, Finset.sum_empty, cone] <;> norm_num
  | @insert i s hi ih =>
    have step : wp r (insert i s) =
        (1 - Polynomial.monomial 2 ((r i)^2)) * wp r s := by simp [wp, hi]
    simp only [step, mzero, mone, mtwo, csub, cone, cmono,
      ih.1, ih.2.1, ih.2.2, Finset.sum_insert hi] <;> norm_num <;> ring

theorem quadratic_budget (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) :
    (∑ s : Finset ι, (layer f r s 1)^2) +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f r s 2) =
    ∑ s : Finset ι, (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
  classical
  have he : (∑ s : Finset ι, wp r s * (jp f r s)^2) = 1 := by
    apply Polynomial.funext
    intro t
    change Polynomial.evalRingHom t _ = Polynomial.evalRingHom t _
    simp only [map_sum, map_mul, map_pow, map_one, weval, jeval]
    exact boolean_energy f hf _
  have per (s : Finset ι) :
      (wp r s * (jp f r s)^2).coeff 2 =
        ((layer f r s 1)^2 + 2 * (fourierCoeff f s * layer f r s 2)) -
        (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
    obtain ⟨h₀,h₁,h₂⟩ := wcoeff r s
    rw [pow_two, mtwo]
    simp only [mzero, mone, mtwo, h₀, h₁, h₂, jcoeff, layer_zero]
    ring
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 2) he
  change (∑ s : Finset ι, wp r s * (jp f r s)^2).coeff 2 =
    (1 : Polynomial ℝ).coeff 2 at hc
  rw [csum, cone] at hc
  simp only [per, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, if_neg (by decide : ¬ (0 : ℕ) = 2)] at hc
  linarith only [hc]

theorem weighted_nested_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f r s 2) ≤
    ∑ s : Finset ι, (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
  classical
  have h := Finset.single_le_sum (f := fun s : Finset ι => (layer f r s 1)^2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ (∅ : Finset ι))
  rw [layer_one_empty] at h
  linarith only [h, quadratic_budget f hf r]

private theorem mean_le_cap (f : Cube ι → ℝ) (hf : IsBoolean f)
    (v : Finset ι → ℝ) (D : ℝ) (cap : ∀ s, fourierCoeff f s ≠ 0 → v s ≤ D) :
    (∑ s, v s * (fourierCoeff f s)^2) ≤ D := by
  classical
  calc
    _ ≤ ∑ s : Finset ι, D * (fourierCoeff f s)^2 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : fourierCoeff f s = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (cap s h) (sq_nonneg _)
    _ = D := by rw [← Finset.mul_sum, mass_sq f hf, mul_one]

theorem weighted_cost_of_nonnegative_interference
    (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) (D : ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, (r i)^2) ≤ D)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f r s 2) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ D := by
  linarith only [weighted_nested_bound f hf r, mean_le_cap f hf _ D cap, hn]

private theorem card_bound (f : Cube ι → ℝ) (s : Finset ι) (hs : fourierCoeff f s ≠ 0) :
    s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

theorem sharp_of_nonnegative_interference (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f (fun _ => 1) s 2) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have h := weighted_cost_of_nonnegative_interference f hf (fun _ => 1)
    (fourierDegree f) (by
      intro s hs
      have hm := card_bound f s hs
      simpa using (show (s.card : ℝ) ≤ (fourierDegree f : ℝ) by exact_mod_cast hm)) hn
  have hh : (singletonSum f)^2 ≤ (fourierDegree f : ℝ) := by
    simpa [singletonSum] using h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))

-- Count only extensions by two coordinates whose coefficient has opposite sign.
noncomputable def negPairs (f : Cube ι → ℝ) (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact ((Finset.univ \ s).powersetCard 2).filter
    (fun u => fourierCoeff f s * fourierCoeff f (s ∪ u) < 0)

private theorem plain_two (f : Cube ι → ℝ) (s : Finset ι) :
    layer f (fun _ => 1) s 2 =
      ∑ u ∈ (Finset.univ \ s).powersetCard 2, fourierCoeff f (s ∪ u) := by
  classical
  have he : ((Finset.univ \ s).powerset.filter (fun u => u.card = 2)) =
      (Finset.univ \ s).powersetCard 2 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have ho (u : Finset ι) : (∏ _i ∈ u, (1 : ℝ)) = 1 := by simp
  simp only [layer, ho, mul_one, ← Finset.sum_filter, he]

private theorem pair_reindex (v : Finset ι → ℝ) :
    (∑ s : Finset ι, ∑ u ∈ (Finset.univ \ s).powersetCard 2, v (s ∪ u)) =
      ∑ t : Finset ι, (t.card.choose 2 : ℝ) * v t := by
  classical
  have mask (U : Finset (Finset ι)) (g : Finset ι → ℝ) :
      (∑ u ∈ U, g u) = ∑ u : Finset ι, if u ∈ U then g u else 0 := by
    have h : Finset.univ.filter (fun u : Finset ι => u ∈ U) = U := by ext; simp
    rw [← Finset.sum_filter, h]
  have back (s u : Finset ι) (hu : u ⊆ Finset.univ \ s) : (s ∪ u) \ u = s := by
    ext i
    have h : i ∈ u → i ∉ s := fun hi => (Finset.mem_sdiff.mp (hu hi)).2
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have switch (u : Finset ι) :
      (∑ s : Finset ι, if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0) =
      ∑ t : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => s ∪ u) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨fun i hi => Finset.mem_union.mpr (Or.inr hi), hc⟩⟩
    · intro s hs t ht he
      have hs' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).2).1
      have ht' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).2).1
      exact (back s u hs').symm.trans
        ((congrArg (fun k : Finset ι => k \ u) he).trans (back t u ht'))
    · intro t ht
      obtain ⟨hut,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).2
      refine ⟨t \ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨?_,hc⟩⟩, ?_⟩
      · intro i hi
        simp [hi]
      · ext i
        have h : i ∈ u → i ∈ t := fun hi => hut hi
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
    · intro s _
      rfl
  calc
    _ = ∑ s : Finset ι, ∑ u : Finset ι,
          if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0 := by
      exact Finset.sum_congr rfl fun s _ => mask _ _
    _ = ∑ u : Finset ι, ∑ s : Finset ι,
          if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0 := Finset.sum_comm
    _ = ∑ u : Finset ι, ∑ t : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 :=
      Finset.sum_congr rfl fun u _ => switch u
    _ = ∑ t : Finset ι, ∑ u : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = ∑ _u ∈ t.powersetCard 2, v t := (mask _ (fun _ => v t)).symm
        _ = _ := by simp [Finset.card_powersetCard]

private theorem neg_row (f : Cube ι → ℝ) (s : Finset ι) (z : ℝ) (hz : 0 ≤ z) :
    -(2*z) * (fourierCoeff f s * layer f (fun _ => 1) s 2) ≤
      ((negPairs f s).card : ℝ) * (z * fourierCoeff f s)^2 +
        ∑ u ∈ (Finset.univ \ s).powersetCard 2, (fourierCoeff f (s ∪ u))^2 := by
  classical
  let U := (Finset.univ \ s).powersetCard 2
  let a := fourierCoeff f s
  let b (u : Finset ι) := fourierCoeff f (s ∪ u)
  have point (u : Finset ι) : -(2*z) * (a*b u) ≤
      (if a*b u < 0 then (z*a)^2 else 0) + (b u)^2 := by
    by_cases h : a*b u < 0
    · rw [if_pos h]
      nlinarith only [sq_nonneg (z*a+b u)]
    · rw [if_neg h, zero_add]
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) (le_of_not_gt h)).trans
        (sq_nonneg _)
  have H := Finset.sum_le_sum (s := U) fun u _ => point u
  rw [plain_two]
  change -(2*z)*(a * ∑ u ∈ U, b u) ≤
    ((U.filter (fun u => a*b u < 0)).card : ℝ) * (z*a)^2 + ∑ u ∈ U, (b u)^2
  simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] using H

-- The two costs are the Fourier-square averages of the number of negative
-- extensions above a mask and of the number of pairs below a mask.
theorem branching_budget (f : Cube ι → ℝ) (hf : IsBoolean f) (z : ℝ) (hz : 0 ≤ z) :
    z * ((singletonSum f)^2 - ∑ s : Finset ι, (s.card : ℝ) * (fourierCoeff f s)^2) ≤
      z^2 * (∑ s : Finset ι, ((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) +
        ∑ s : Finset ι, (s.card.choose 2 : ℝ) * (fourierCoeff f s)^2 := by
  classical
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset ι)))
    fun s _ => neg_row f s z hz
  rw [← Finset.mul_sum, Finset.sum_add_distrib, pair_reindex] at H
  have row (s : Finset ι) : ((negPairs f s).card : ℝ) * (z * fourierCoeff f s)^2 =
      z^2 * (((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) := by ring
  simp only [row, ← Finset.mul_sum] at H
  have h : (singletonSum f)^2 +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f (fun _ => 1) s 2) ≤
      ∑ s : Finset ι, (s.card : ℝ) * (fourierCoeff f s)^2 := by
    simpa [singletonSum] using weighted_nested_bound f hf (fun _ => 1)
  nlinarith only [H, mul_le_mul_of_nonneg_left h hz]

theorem sqrt_degree_of_mean_branching (f : Cube ι → ℝ) (hf : IsBoolean f)
    (B : ℝ) (hB : (∑ s : Finset ι, ((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) ≤ B) :
    singletonSum f ≤ Real.sqrt ((B+2) * (fourierDegree f : ℝ)) := by
  classical
  let d : ℕ := fourierDegree f
  by_cases hd : d = 0
  · have zero (i : ι) : fourierCoeff f {i} = 0 := by
      by_contra hn
      have h : ({i} : Finset ι).card ≤ d := card_bound f _ hn
      simp [hd] at h
    change singletonSum f ≤ Real.sqrt ((B+2) * (d : ℝ))
    simp [singletonSum, zero, hd]
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have I := mean_le_cap f hf (fun s => (s.card : ℝ)) (d : ℝ) (by
    intro s hs
    exact_mod_cast card_bound f s hs)
  have H := mean_le_cap f hf (fun s => (s.card.choose 2 : ℝ)) ((d : ℝ)^2) (by
    intro s hs
    have hc : s.card ≤ d := card_bound f s hs
    have hc' : s.card.choose 2 ≤ d*d := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (by
        first
        | exact Nat.mul_le_mul hc ((Nat.sub_le _ _).trans hc)
        | exact Nat.mul_le_mul ((Nat.sub_le _ _).trans hc) hc)
    simpa only [pow_two] using (show (s.card.choose 2 : ℝ) ≤ (d : ℝ)*d by exact_mod_cast hc'))
  have hb := branching_budget f hf (d : ℝ) hp.le
  have hsq : (singletonSum f)^2 ≤ (B+2) * (d : ℝ) := by
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hp
    nlinarith only [hb, H, mul_le_mul_of_nonneg_left I hp.le,
      mul_le_mul_of_nonneg_left hB (sq_nonneg (d : ℝ))]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))

end BiasJet



end Problem
