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

namespace WeightedTensor

noncomputable section

open scoped Classical

set_option maxHeartbeats 2000000

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem meanCongr {A : Type*} {i j : Fintype A} {u v : A → ℝ}
    (h : ∀ x, u x = v x) : @average A i u = @average A j v := by
  cases Subsingleton.elim i j
  rw [funext h]

private theorem meanEquiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (v : B → ℝ) :
    average (fun x => v (e x)) = average v := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp v]

private theorem meanMix {A K : Type*} [Fintype A] [Fintype K]
    (w : K → ℝ) (v : K → A → ℝ) :
    average (fun x => ∑ k, w k * v k x) = ∑ k, w k * average (v k) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

private theorem meanSum {A K : Type*} [Fintype A] [Fintype K]
    (v : K → A → ℝ) :
    average (fun x => ∑ k, v k x) = ∑ k, average (v k) := by
  simpa only [one_mul] using meanMix (fun _ : K => 1) v

private theorem meanProd {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (v : K → A → ℝ) :
    average (fun x : K → A => ∏ k, v k (x k)) = ∏ k, average (v k) := by
  classical
  unfold average
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib]
  simp [Fintype.card_pi]

private theorem meanLeSome {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ) :
    ∃ x, average v ≤ v x := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hc : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A).ne'
  refine ⟨x, ?_⟩
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _y : A, v x :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx) (by positivity)
    _ = _ := by simp [hc]

private theorem nzCard (f : Cube I → ℝ) (s : Finset I)
    (h : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)

private theorem expansion (g : Cube I → ℝ) (x : Cube I) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  let c : ℝ := Fintype.card (Cube I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube I)).ne'
  have kernel (y : Cube I) :
      (∑ s : Finset I, character s y * character s x) = if y = x then c else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        simp [Finset.prod_one_add, character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with he
        · subst y
          have bit (b : Bool) : 1 + sign b * sign b = 2 := by
            cases b <;> norm_num [sign]
          simp [bit, c, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact he (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = ∑ s : Finset I, c⁻¹ * ∑ y : Cube I, g y * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [fourierCoeff, average, c, mul_assoc, Finset.sum_mul]
    _ = c⁻¹ * ∑ y : Cube I, g y * ∑ s : Finset I, character s y * character s x := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (g x * c) := by simp [kernel, mul_ite]
    _ = _ := by field_simp [hc]

private theorem oneCoeff (t : Finset J) :
    fourierCoeff (fun _ : Cube J => (1 : ℝ)) t = if t = ∅ then 1 else 0 := by
  classical
  by_cases h : t = ∅
  · subst t
    simpa [fourierCoeff, CylinderCharge.density] using
      CylinderCharge.density_character (fun _ : J => (0 : ℝ)) (∅ : Finset J)
  · have hn : t.card ≠ 0 := fun h' => h (Finset.card_eq_zero.mp h')
    simpa [fourierCoeff, CylinderCharge.density, h, hn] using
      CylinderCharge.density_character (fun _ : J => (0 : ℝ)) t

private def rows : Cube (I × J) ≃ (I → Cube J) where
  toFun x i j := x (i,j)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private def fiber (t : Finset (I × J)) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => (i,j) ∈ t)

private theorem charMask [DecidableEq I] (s : Finset I) (x : Cube I) :
    character s x = ∏ i, if i ∈ s then sign (x i) else 1 := by
  classical
  symm
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      simp [hi]
    _ = _ := Finset.prod_congr rfl fun i hi => if_pos hi

private theorem charRows (t : Finset (I × J)) (x : Cube (I × J)) :
    character t x = ∏ i, character (fiber t i) (rows x i) := by
  classical
  calc
    _ = ∏ p, if p ∈ t then sign (x p) else 1 := charMask _ _
    _ = ∏ i, ∏ j, if (i,j) ∈ t then sign (x (i,j)) else 1 := by
      rw [Fintype.prod_prod_type]
    _ = _ := by simp [charMask, fiber, rows]

private def sub (g : Cube I → ℝ) (b : I → Cube J → Bool) (x : Cube (I × J)) : ℝ :=
  g (fun i => b i (rows x i))

private theorem subCoeff [DecidableEq I] (g : Cube I → ℝ) (b : I → Cube J → Bool)
    (t : Finset (I × J)) :
    fourierCoeff (sub g b) t =
      ∑ s, fourierCoeff g s * ∏ i,
        if i ∈ s then fourierCoeff (fun x => sign (b i x)) (fiber t i)
        else if fiber t i = ∅ then 1 else 0 := by
  classical
  let B (i : I) (s : Finset I) (v : Cube J) :=
    (if i ∈ s then sign (b i v) else 1) * character (fiber t i) v
  have point (x : Cube (I × J)) :
      sub g b x * character t x =
        ∑ s, fourierCoeff g s * ∏ i, B i s (rows x i) := by
    change g (fun i => b i (rows x i)) * character t x = _
    rw [← expansion g (fun i => b i (rows x i)), charRows, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [charMask s]
    simp only [B, Finset.prod_mul_distrib, mul_assoc]
  calc
    _ = average (fun x : Cube (I × J) =>
        ∑ s, fourierCoeff g s * ∏ i, B i s (rows x i)) := by
      conv_lhs => unfold fourierCoeff
      exact meanCongr point
    _ = ∑ s, fourierCoeff g s * ∏ i, average (B i s) := by
      rw [meanMix]
      apply Finset.sum_congr rfl
      intro s _
      apply congrArg (fun r : ℝ => fourierCoeff g s * r)
      exact (meanEquiv rows (fun x : I → Cube J => ∏ i, B i s (x i))).trans
        (meanProd (fun i => B i s))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      apply congrArg (fun r : ℝ => fourierCoeff g s * r)
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [B, hi, fourierCoeff]
      · simpa [B, hi, fourierCoeff] using oneCoeff (fiber t i)

private theorem sumMask (s : Finset I) [DecidableEq I] (a : I → ℕ) :
    (∑ i : I, if i ∈ s then a i else 0) = ∑ i ∈ s, a i := by
  classical
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter, h]

private theorem cardRows (t : Finset (I × J)) : (∑ i, (fiber t i).card) = t.card := by
  classical
  calc
    _ = ∑ i, ∑ j, if (i,j) ∈ t then (1 : ℕ) else 0 := by simp [fiber]
    _ = ∑ p : I × J, if p ∈ t then (1 : ℕ) else 0 := by rw [Fintype.sum_prod_type]
    _ = _ := by simp [sumMask t (fun _ => 1)]

private theorem subDegree (g : Cube I → ℝ) (b : I → Cube J → Bool) (d : I → ℕ) (D : ℕ)
    (hb : ∀ i t, fourierCoeff (fun x => sign (b i x)) t ≠ 0 → t.card ≤ d i)
    (hc : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, d i) ≤ D) :
    fourierDegree (sub g b) ≤ D := by
  classical
  apply Finset.sup_le
  intro t ht
  have h := (Finset.mem_filter.mp ht).2
  rw [subCoeff] at h
  let K (s : Finset I) (i : I) : ℝ :=
    if i ∈ s then fourierCoeff (fun x => sign (b i x)) (fiber t i)
    else if fiber t i = ∅ then 1 else 0
  change (∑ s, fourierCoeff g s * ∏ i, K s i) ≠ 0 at h
  obtain ⟨s, hs⟩ : ∃ s : Finset I, fourierCoeff g s * ∏ i, K s i ≠ 0 := by
    by_contra! hz
    exact h (Finset.sum_eq_zero fun s _ => hz s)
  have hk (i : I) : K s i ≠ 0 := fun hz =>
    (mul_ne_zero_iff.mp hs).2 (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  calc
    t.card = ∑ i, (fiber t i).card := (cardRows t).symm
    _ ≤ ∑ i : I, if i ∈ s then d i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        exact hb i _ (by simpa [K, hi] using hk i)
      · have he : fiber t i = ∅ := by
          by_contra hn
          exact hk i (by simp [K, hi, hn])
        simp [hi, he]
    _ = _ := sumMask s d
    _ ≤ D := hc s (mul_ne_zero_iff.mp hs).1

private theorem xorCancel (z u : Bool) : Bool.xor z (Bool.xor z u) = u := by
  cases z <;> cases u <;> rfl

private def flipCube (z : Bool) : Cube J ≃ Cube J where
  toFun x j := Bool.xor z (x j)
  invFun x j := Bool.xor z (x j)
  left_inv x := funext fun j => xorCancel z (x j)
  right_inv x := funext fun j => xorCancel z (x j)

private theorem signXor (u v : Bool) : sign (Bool.xor u v) = sign u * sign v := by
  cases u <;> cases v <;> norm_num [sign]

private def pick (f : Cube J → ℝ) (z : Bool) (x : Cube J) : Bool := by
  classical
  exact Bool.xor z (decide (f (flipCube z x) = -1))

private theorem pickCoeff (f : Cube J → ℝ) (hf : IsBoolean f) (z : Bool) (t : Finset J) :
    fourierCoeff (fun x => sign (pick f z x)) t =
      sign z ^ (t.card + 1) * fourierCoeff f t := by
  classical
  have sb (x : Cube J) : sign (pick f z x) = sign z * f (flipCube z x) := by
    rw [pick, signXor]
    rcases hf (flipCube z x) with h | h <;>
      simp [h, sign, show (1 : ℝ) ≠ -1 by norm_num]
  have ch (x : Cube J) : character t (flipCube z x) = sign z ^ t.card * character t x := by
    simp [character, flipCube, signXor, Finset.prod_mul_distrib]
  have inv (x : Cube J) : flipCube z (flipCube z x) = x := (flipCube z).left_inv x
  calc
    _ = average (fun x => sign (pick f z (flipCube z x)) * character t (flipCube z x)) :=
      (meanEquiv (flipCube z) (fun x => sign (pick f z x) * character t x)).symm
    _ = average (fun x : Cube J => sign z ^ (t.card+1) * (f x * character t x)) := by
      apply meanCongr
      intro x
      rw [sb, inv, ch, pow_succ]
      ring
    _ = _ := by unfold fourierCoeff average; rw [← Finset.mul_sum]; ring

private theorem singleFiber [DecidableEq I] (i k : I) (j : J) :
    fiber ({(i,j)} : Finset (I × J)) k = if k = i then {j} else ∅ := by
  classical
  ext l
  by_cases h : k = i <;> simp [fiber, h, Prod.ext_iff]

private theorem tensorStep (g : Cube I → ℝ) (f : I → Cube J → ℝ)
    (hg : IsBoolean g) (hf : ∀ i, IsBoolean (f i)) (D : ℕ)
    (cap : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, fourierDegree (f i)) ≤ D) :
    ∃ h : Cube (I × J) → ℝ, IsBoolean h ∧ fourierDegree h ≤ D ∧
      (∑ i, fourierCoeff g {i} * singletonSum (f i)) ≤ singletonSum h := by
  classical
  let G (z : Cube I) := sub g (fun i => pick (f i) (z i))
  have entry (i : I) (j : J) :
      average (fun z : Cube I => fourierCoeff (G z) {(i,j)}) =
        fourierCoeff g {i} * fourierCoeff (f i) {j} := by
    let V (s : Finset I) (k : I) (u : Bool) : ℝ :=
      if k ∈ s then fourierCoeff (fun x => sign (pick (f k) u x)) (fiber {(i,j)} k)
      else if fiber {(i,j)} k = ∅ then 1 else 0
    have v (s : Finset I) (k : I) :
        average (V s k) =
          if k = i then (if k ∈ s then fourierCoeff (f k) {j} else 0)
          else (if k ∈ s then 0 else 1) := by
      by_cases he : k = i
      · subst k
        by_cases hm : i ∈ s <;>
          simp [average, V, singleFiber, hm, pickCoeff (f i) (hf i)] <;>
          norm_num [sign] <;> ring
      · by_cases hm : k ∈ s <;>
          simp [average, V, singleFiber, he, hm, pickCoeff (f k) (hf k)] <;>
          norm_num [sign] <;> ring
    have prod (s : Finset I) :
        (∏ k, average (V s k)) = if s = {i} then fourierCoeff (f i) {j} else 0 := by
      by_cases he : s = {i}
      · subst s
        rw [if_pos rfl, Finset.prod_eq_single i]
        · simp [v]
        · intro k _ hki
          simp [v, hki]
        · simp
      · rw [if_neg he]
        obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ s ↔ k = i) := by
          by_contra! hall
          exact he (Finset.ext fun k => by simpa using hall k)
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        by_cases hki : k = i <;> by_cases hks : k ∈ s <;> simp_all [v]
    calc
      _ = average (fun z : Cube I => ∑ s, fourierCoeff g s * ∏ k, V s k (z k)) := by
        apply meanCongr
        intro z
        exact subCoeff g (fun i => pick (f i) (z i)) {(i,j)}
      _ = ∑ s, fourierCoeff g s * ∏ k, average (V s k) := by
        rw [meanMix]
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg (fun r : ℝ => fourierCoeff g s * r) (meanProd (V s))
      _ = _ := by simp [prod, mul_ite]
  obtain ⟨z, hz⟩ := meanLeSome (fun z => singletonSum (G z))
  refine ⟨G z, fun x => hg _, subDegree _ _ _ D ?_ cap, ?_⟩
  · intro i t hn
    rw [pickCoeff (f i) (hf i)] at hn
    exact nzCard (f i) t (mul_ne_zero_iff.mp hn).2
  · refine le_trans (le_of_eq ?_) hz
    symm
    change average (fun z : Cube I => ∑ p : I × J, fourierCoeff (G z) {p}) = _
    rw [meanSum, Fintype.sum_prod_type]
    simp only [entry, singletonSum, Finset.mul_sum]

private def pull (e : I ≃ J) : Cube J ≃ Cube I where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext i; simp

private theorem copyCoeff (e : I ≃ J) (f : Cube I → ℝ) (s : Finset J) :
    fourierCoeff (fun x => f (pull e x)) s = fourierCoeff f (s.map e.symm.toEmbedding) := by
  classical
  calc
    _ = average (fun x : Cube J =>
          f (pull e x) * character (s.map e.symm.toEmbedding) (pull e x)) := by
      simp [fourierCoeff, character, pull]
    _ = _ := meanEquiv (pull e)
      (fun x : Cube I => f x * character (s.map e.symm.toEmbedding) x)

private theorem copyFin (f : Cube I → ℝ) (hf : IsBoolean f) :
    ∃ g : Cube (Fin (Fintype.card I)) → ℝ, IsBoolean g ∧
      fourierDegree g ≤ fourierDegree f ∧ singletonSum g = singletonSum f := by
  classical
  let e := Fintype.equivFin I
  refine ⟨fun x => f (pull e x), fun x => hf _, ?_, ?_⟩
  · apply Finset.sup_le
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    rw [copyCoeff] at h
    simpa using nzCard f _ h
  · calc
      _ = ∑ j, fourierCoeff f {e.symm j} := by simp [singletonSum, copyCoeff]
      _ = _ := e.symm.sum_comp (fun i => fourierCoeff f {i})

private theorem absStep (g : Cube I → ℝ) (f : I → Cube J → ℝ)
    (hg : IsBoolean g) (hf : ∀ i, IsBoolean (f i)) (D : ℕ)
    (cap : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, fourierDegree (f i)) ≤ D) :
    ∃ h : Cube (Fin (Fintype.card (I × J))) → ℝ, IsBoolean h ∧ fourierDegree h ≤ D ∧
      (∑ i, |fourierCoeff g {i}| * singletonSum (f i)) ≤ singletonSum h := by
  classical
  have align (i : I) : ∃ v : Cube J → ℝ, IsBoolean v ∧
      fourierDegree v = fourierDegree (f i) ∧
      fourierCoeff g {i} * singletonSum v = |fourierCoeff g {i}| * singletonSum (f i) := by
    by_cases ha : 0 ≤ fourierCoeff g {i}
    · exact ⟨f i, hf i, rfl, by rw [abs_of_nonneg ha]⟩
    · let v (x : Cube J) := -(f i x)
      have cf (s : Finset J) : fourierCoeff v s = -fourierCoeff (f i) s := by
        simp [fourierCoeff, v, average, Finset.sum_neg_distrib]
      refine ⟨v, ?_, ?_, ?_⟩
      · intro x
        rcases hf i x with h | h <;> simp [v,h]
      · simp [fourierDegree, cf]
      · simp [singletonSum, cf, abs_of_neg (lt_of_not_ge ha), Finset.sum_neg_distrib]
  choose v bv dv lv using align
  obtain ⟨u, bu, du, lu⟩ := tensorStep g v hg bv D (by simpa only [dv] using cap)
  obtain ⟨h, bh, dh, lh⟩ := copyFin u bu
  exact ⟨h, bh, dh.trans du, by simpa only [lv, lh] using lu⟩

private theorem dictator (i : I) :
    ∃ g : Cube I → ℝ, IsBoolean g ∧ fourierDegree g ≤ 1 ∧ singletonSum g = 1 := by
  classical
  let g (x : Cube I) := sign (x i)
  have cf (t : Finset I) : fourierCoeff g t = if t = {i} then 1 else 0 := by
    let B (k : I) (u : Bool) :=
      (if k = i then sign u else 1) * (if k ∈ t then sign u else 1)
    have bit (k : I) : average (B k) = if (k = i ↔ k ∈ t) then 1 else 0 := by
      by_cases hk : k = i
      · subst k
        by_cases hm : i ∈ t <;> norm_num [B, average, hm, sign]
      · by_cases hm : k ∈ t <;> norm_num [B, average, hk, hm, sign]
    calc
      _ = average (fun x : Cube I => ∏ k, B k (x k)) := by
        apply meanCongr
        intro x
        have hi : (∏ k : I, if k = i then sign (x k) else 1) = sign (x i) := by
          simpa only [Finset.mem_singleton, character, Finset.prod_singleton] using
            (charMask ({i} : Finset I) x).symm
        change sign (x i) * character t x = ∏ k, B k (x k)
        rw [charMask t]
        simp only [B, Finset.prod_mul_distrib, hi]
      _ = ∏ k, average (B k) := meanProd B
      _ = _ := by
        by_cases he : t = {i}
        · subst t
          simp [bit]
        · rw [if_neg he]
          obtain ⟨k, hk⟩ : ∃ k, ¬ (k = i ↔ k ∈ t) := by
            by_contra! hall
            exact he (Finset.ext fun k => by simpa using (hall k).symm)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [bit,hk])
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    cases h : x i <;> simp [g, sign, h]
  · apply Finset.sup_le
    intro s hs
    by_cases h : s = {i}
    · simp [h]
    · exact ((Finset.mem_filter.mp hs).2 (by simp [cf,h])).elim
  · simp [singletonSum, cf]

private theorem seed {m j : ℕ} (hm : 0 < m) {T L A : ℝ} (hL : 1 < L)
    (hj : L^j ≤ T) (ht : T < L) :
    ∃ g : Cube (Fin m) → ℝ, IsBoolean g ∧ (fourierDegree g : ℝ) ≤ T^2 ∧
      A^j*T ≤ L*singletonSum g := by
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL.le (n := j)) (le_trans zero_le_one hL.le)
      rw [pow_succ] at hj
      linarith
  subst j
  simp only [pow_zero] at hj ⊢
  obtain ⟨g, bg, dg, lg⟩ := dictator (⟨0, hm⟩ : Fin m)
  refine ⟨g, bg, ?_, ?_⟩
  · have h : (fourierDegree g : ℝ) ≤ 1 := by exact_mod_cast dg
    nlinarith only [h, hj, sq_nonneg (T-1)]
  · simpa [lg] using ht.le

private theorem build {n : ℕ} (hn : 0 < n) (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (r : Fin n → ℝ) (A B L : ℝ) (eqA : A = ∑ i, |fourierCoeff f {i}| * r i)
    (hA : 1 < A) (hB : 1 < B) (hL : 1 < L) (hr : ∀ i, 0 ≤ r i)
    (lo : ∀ i, 1 ≤ L*r i) (hi : ∀ i, B*r i ≤ 1)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i^2) ≤ 1) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (j : ℕ) (T : ℝ), L^j ≤ T → T ≤ B^k →
      ∃ g : Cube (Fin m) → ℝ, IsBoolean g ∧ (fourierDegree g : ℝ) ≤ T^2 ∧
        A^j*T ≤ L*singletonSum g := by
  classical
  have Lpos : 0 < L := zero_lt_one.trans hL
  have Bpos : 0 < B := zero_lt_one.trans hB
  induction k with
  | zero =>
    refine ⟨1, Nat.zero_lt_one, fun j T hj ht => seed Nat.zero_lt_one hL hj ?_⟩
    simpa using lt_of_le_of_lt ht (show B^0 < L by simpa using hL)
  | succ k ih =>
    obtain ⟨m, hm, ih⟩ := ih
    let m' := Fintype.card (Fin n × Fin m)
    have hm' : 0 < m' := by simpa [m'] using Nat.mul_pos hn hm
    refine ⟨m', hm', ?_⟩
    intro j T hj ht
    by_cases hsmall : T < L
    · exact seed hm' hL hj hsmall
    have hbig := le_of_not_gt hsmall
    have tpos : 0 < T := Lpos.trans_le hbig
    have low (i : Fin n) : L^(j-1) ≤ T*r i := by
      cases j with
      | zero =>
        simpa using (lo i).trans (mul_le_mul_of_nonneg_right hbig (hr i))
      | succ j =>
        change L^j ≤ T*r i
        calc
          L^j = L^j*1 := (mul_one _).symm
          _ ≤ L^j*(L*r i) := mul_le_mul_of_nonneg_left (lo i) (by positivity)
          _ = L^(j+1)*r i := by rw [pow_succ, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right hj (hr i)
    have high (i : Fin n) : T*r i ≤ B^k := by
      calc
        _ ≤ B^(k+1)*r i := mul_le_mul_of_nonneg_right ht (hr i)
        _ = B^k*(B*r i) := by rw [pow_succ, mul_assoc]
        _ ≤ B^k*1 := mul_le_mul_of_nonneg_left (hi i) (by positivity)
        _ = _ := mul_one _
    choose g bg dg lg using fun i => ih (j-1) (T*r i) (low i) (high i)
    have budget (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, fourierDegree (g i)) ≤ ⌊T^2⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ ∑ i ∈ s, (T*r i)^2 := Finset.sum_le_sum fun i _ => dg i
        _ = T^2 * ∑ i ∈ s, r i^2 := by simp only [Finset.mul_sum, mul_pow]
        _ ≤ T^2*1 := mul_le_mul_of_nonneg_left (cap s hs) (sq_nonneg _)
        _ = _ := mul_one _
    obtain ⟨v, bv, dv, lv⟩ := absStep f g hf bg _ budget
    refine ⟨v, bv, ?_, ?_⟩
    · have h : (fourierDegree v : ℝ) ≤ (⌊T^2⌋₊ : ℝ) := by exact_mod_cast dv
      exact h.trans (Nat.floor_le (sq_nonneg T))
    · have aj : A^j ≤ A^(j-1)*A := by
        cases j with
        | zero => simpa using hA.le
        | succ j => simp [pow_succ]
      calc
        A^j*T ≤ (A^(j-1)*A)*T := mul_le_mul_of_nonneg_right aj tpos.le
        _ = (A^(j-1)*T) * ∑ i, |fourierCoeff f {i}| * r i := by rw [← eqA]; ring
        _ = ∑ i, |fourierCoeff f {i}| * (A^(j-1)*(T*r i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, |fourierCoeff f {i}| * (L*singletonSum (g i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lg i) (abs_nonneg _)
        _ = L * ∑ i, |fourierCoeff f {i}| * singletonSum (g i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lv Lpos.le

theorem notP_of_weighted {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i^2) ≤ 1)
    (gain : 1 < ∑ i, |fourierCoeff f {i}| * r i) : ¬ P := by
  classical
  rintro ⟨C, hC⟩
  have hn : 0 < n := by
    by_contra! hh
    have hn0 : n = 0 := by omega
    subst n
    simp at gain
    exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) gain
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let A := ∑ i, |fourierCoeff f {i}| * r i
  let L := 1 / r u + 1
  let B := 1 / r v
  have hL : 1 < L := by
    dsimp [L]
    linarith only [one_div_pos.mpr (hr u).1]
  have hB : 1 < B := (lt_div_iff₀ (hr v).1).mpr (by simpa using (hr v).2)
  have Lpos := zero_lt_one.trans hL
  have Bpos := zero_lt_one.trans hB
  have lo (i : Fin n) : 1 ≤ L*r i := by
    calc
      (1 : ℝ) = (1/r u)*r u := (div_mul_cancel₀ _ (hr u).1.ne').symm
      _ ≤ L*r u := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (hr u).1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu i (Finset.mem_univ i)) Lpos.le
  have hi (i : Fin n) : B*r i ≤ 1 := by
    calc
      _ ≤ B*r v := mul_le_mul_of_nonneg_left (hv i (Finset.mem_univ i)) Bpos.le
      _ = _ := div_mul_cancel₀ _ (hr v).1.ne'
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (L * max C 1) (show 1 < A from gain)
  let T := L^j
  have tpos : 0 < T := pow_pos Lpos _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T hB
  obtain ⟨m, _, make⟩ :=
    build hn f hf r A B L rfl gain hB hL (fun i => (hr i).1.le) lo hi cap k
  obtain ⟨g, bg, dg, lg⟩ := make j T le_rfl hk.le
  have ds : Real.sqrt (fourierDegree g) ≤ T :=
    (Real.sqrt_le_sqrt dg).trans_eq (Real.sqrt_sq tpos.le)
  have bound : singletonSum g ≤ max C 1 * T := calc
    _ ≤ C * Real.sqrt (fourierDegree g) := hC m g bg
    _ ≤ max C 1 * Real.sqrt (fourierDegree g) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left ds (zero_le_one.trans (le_max_right _ _))
  nlinarith only [mul_lt_mul_of_pos_right hj tpos, lg, mul_le_mul_of_nonneg_left bound Lpos.le]

theorem P_iff_weighted : P ↔
    ∀ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f → ∀ r : Fin n → ℝ,
      (∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1) →
      (∑ i, |fourierCoeff f {i}| * |r i|) ≤ 1 := by
  classical
  constructor
  · intro hP n f hf r cap
    by_contra! gain
    let a (i : Fin n) := |fourierCoeff f {i}|
    let w (i : Fin n) := if fourierCoeff f {i} = 0 then 0 else |r i|
    have hw (i : Fin n) : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases hi : fourierCoeff f {i} = 0
      · simp [w, hi]
      · have hs : |r i| ^ 2 ≤ (1 : ℝ) := by
          simpa only [sq_abs, Finset.sum_singleton] using cap {i} hi
        have hle : |r i| ≤ 1 := by nlinarith only [hs, sq_nonneg (|r i| - 1)]
        simpa only [w, if_neg hi] using And.intro (abs_nonneg (r i)) hle
    have wcap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, w i ^ 2) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum (g := fun i => r i ^ 2) ?_) (cap s hs)
      intro i _
      by_cases hi : fourierCoeff f {i} = 0 <;> simp [w, hi, sq_abs, sq_nonneg]
    let A := ∑ i, a i * w i
    have hA : 1 < A := by
      have e : A = ∑ i, |fourierCoeff f {i}| * |r i| := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : fourierCoeff f {i} = 0 <;> simp [a, w, hi]
      rwa [e]
    have hApos := zero_lt_one.trans hA
    obtain ⟨t, ht, ht1⟩ := exists_between
      (show 1 / A < 1 from (div_lt_iff₀ hApos).mpr (by simpa using hA))
    have ht0 : 0 < t := (one_div_pos.mpr hApos).trans ht
    have hsub := sub_pos.mpr ht1
    let b : ℝ := 1 / ((n : ℝ) + 2)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hden : 0 < (n : ℝ) + 2 := by linarith
    have hb : 0 < b := one_div_pos.mpr hden
    have hb1 : b < 1 := (div_lt_iff₀ hden).mpr (by linarith)
    have bcap (s : Finset (Fin n)) : (∑ _i ∈ s, b^2) ≤ 1 := by
      have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
      have hc' : (s.card : ℝ) ≤ n := by exact_mod_cast hc
      calc
        _ = (s.card : ℝ) * b^2 := by simp [nsmul_eq_mul]
        _ ≤ (s.card : ℝ) * b := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg hb.le hsub.le, mul_nonneg hb.le (sub_nonneg.mpr hb1.le)])
          (Nat.cast_nonneg _)
        _ ≤ ((n : ℝ) + 2) * b := mul_le_mul_of_nonneg_right (by linarith only [hc']) hb.le
        _ = 1 := by dsimp only [b]; rw [mul_comm, div_mul_cancel₀ _ hden.ne']
    let u (i : Fin n) := t * w i + (1-t) * b
    have hu (i : Fin n) : 0 < u i ∧ u i < 1 := by
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg ht0.le (hw i).1) (mul_pos hsub hb), ?_⟩
      calc
        u i < t * 1 + (1-t) * 1 := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (hw i).2 ht0.le) (mul_lt_mul_of_pos_left hb1 hsub)
        _ = 1 := by ring
    have ucap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, u i ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ i ∈ s, (t * w i ^ 2 + (1-t) * b^2) := by
          apply Finset.sum_le_sum
          intro i _
          dsimp only [u]
          nlinarith only [mul_nonneg (mul_nonneg ht0.le hsub.le) (sq_nonneg (w i - b))]
        _ = t * (∑ i ∈ s, w i ^ 2) + (1-t) * (∑ _i ∈ s, b^2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ t * 1 + (1-t) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (wcap s hs) ht0.le)
          (mul_le_mul_of_nonneg_left (bcap s) hsub.le)
        _ = 1 := by ring
    apply notP_of_weighted f hf u hu ucap _ hP
    calc
      1 < t * A := (div_lt_iff₀ hApos).mp ht
      _ = ∑ i, a i * (t * w i) := by
        dsimp only [A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hsub.le hb.le)) (abs_nonneg _)
  · intro H
    refine ⟨1, ?_⟩
    intro n f hf
    rw [one_mul]
    by_cases hz : fourierDegree f = 0
    · have hc (i : Fin n) : fourierCoeff f {i} = 0 := by
        by_contra hi
        have h := nzCard f {i} hi
        simp [hz] at h
      simp [singletonSum, hc, hz]
    · let d : ℝ := Real.sqrt (fourierDegree f)
      have hd : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hz)
      have hd2 : d^2 = (fourierDegree f : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have cap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
          (∑ _i ∈ s, d⁻¹ ^ 2) ≤ 1 := by
        have hc : (s.card : ℝ) ≤ d^2 := by
          rw [hd2]
          exact_mod_cast nzCard f s hs
        calc
          _ = (s.card : ℝ) / d^2 := by simp [div_eq_mul_inv, inv_pow, nsmul_eq_mul]
          _ ≤ 1 := (div_le_iff₀ (pow_pos hd 2)).mpr (by simpa using hc)
      have bound := H n f hf (fun _ => d⁻¹) cap
      have h : (∑ i, |fourierCoeff f {i}|) / d ≤ 1 := by
        simpa only [abs_of_pos (inv_pos.mpr hd), div_eq_mul_inv, Finset.sum_mul] using bound
      change (∑ i, fourierCoeff f {i}) ≤ d
      calc
        _ ≤ ∑ i, |fourierCoeff f {i}| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ d := by simpa using (div_le_iff₀ hd).mp h

end
end WeightedTensor



end Problem
