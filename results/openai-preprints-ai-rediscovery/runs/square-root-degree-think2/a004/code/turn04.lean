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

namespace PackedFold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coeff_eq (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = average (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun I : Fintype (Cube ι) =>
    @average (Cube ι) I (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem cube_kernel (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add, hu]
      simp only [character, Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        have hb (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases hi : x i <;> norm_num [sign, hi]
        simp [hb]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [coeff_eq, average, mul_assoc, Finset.sum_mul]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ * (f x * 2 ^ Fintype.card ι) := by
      simp [hc, cube_kernel, mul_ite]
    _ = _ := by
      have hn : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
      field_simp

private theorem energy (f : Cube ι → ℝ) :
    (∑ s, (fourierCoeff f s)^2) = average (fun x => (f x)^2) := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ x, fourierCoeff f s * (f x * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum]
      simp only [coeff_eq, average]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      unfold average
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = f x * (∑ s, fourierCoeff f s * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = _ := by rw [reconstruct]; ring

private def flip (i : ι) : Cube ι ≃ Cube ι where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem flip_char (i : ι) (s : Finset ι) (x : Cube ι) :
    character s (flip i x) = (if i ∈ s then -1 else 1) * character s x := by
  have hb (j : ι) :
      sign (flip i x j) = (if j = i then (-1 : ℝ) else 1) * sign (x j) := by
    by_cases h : j = i
    · subst j
      cases hx : x i <;> norm_num [flip, sign, hx]
    · simp [flip, h]
  have hp : (∏ j ∈ s, if j = i then (-1 : ℝ) else 1) =
      if i ∈ s then -1 else 1 := by
    by_cases h : i ∈ s
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      exact if_neg (by rintro rfl; exact h hj)
  simp only [character, hb, Finset.prod_mul_distrib, hp]

private noncomputable def cut (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (f x - f (flip i x)) / 2

private theorem cut_coeff (i : ι) (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (cut i f) s = if i ∈ s then fourierCoeff f s else 0 := by
  have hinv (x : Cube ι) : flip i (flip i x) = x := (flip i).left_inv x
  have hchange : (∑ x, f (flip i x) * character s x) =
      ∑ x, f x * character s (flip i x) := by
    simpa only [hinv] using
      (flip i).sum_comp (fun x => f x * character s (flip i x))
  have hs : (∑ x, cut i f x * character s x) =
      ((∑ x, f x * character s x) - ∑ x, f (flip i x) * character s x) / 2 := by
    calc
      _ = ∑ x, (f x * character s x - f (flip i x) * character s x) * (2:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _
        unfold cut
        ring
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib]; ring
  simp only [coeff_eq, average]
  rw [hs, hchange]
  by_cases h : i ∈ s <;> simp [flip_char, h] <;> ring

private theorem pure_ne_zero {g : Cube ι → ℝ} {t : Finset ι}
    (ht : fourierCoeff g t ≠ 0)
    (hu : ∀ u, fourierCoeff g u ≠ 0 → u = t) (x : Cube ι) : g x ≠ 0 := by
  classical
  rw [← reconstruct g x, Finset.sum_eq_single t]
  · apply mul_ne_zero ht
    unfold character
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases h : x i <;> norm_num [sign, h]
  · intro u _ hut
    have hz : fourierCoeff g u = 0 := by
      by_contra hn
      exact hut (hu u hn)
    simp [hz]
  · simp

private theorem paired_energy (i : ι) (v : Cube ι → ℝ)
    (h : ∀ x, (1:ℝ)/4 ≤ (v x)^2 + (v (flip i x))^2) :
    (1:ℝ)/8 ≤ average (fun x => (v x)^2) := by
  have hc : 0 < (Fintype.card (Cube ι) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι))
  have hh : (∑ _x : Cube ι, (1:ℝ)/4) ≤
      ∑ x, ((v x)^2 + (v (flip i x))^2) := Finset.sum_le_sum fun x _ => h x
  have hs := (flip i).sum_comp (fun x => (v x)^2)
  rw [Finset.sum_add_distrib, hs] at hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  unfold average
  rw [mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ hc).mpr
  linarith

theorem pair_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (p : Finset ι)
    (hp : p.card = 2)
    (lim : ∀ t, p ⊆ t → fourierCoeff f t ≠ 0 → t.card ≤ 3)
    (hit : ∃ t, p ⊆ t ∧ fourierCoeff f t ≠ 0) :
    (1:ℝ)/8 ≤ ∑ t : Finset ι, if p ⊆ t then (fourierCoeff f t)^2 else 0 := by
  obtain ⟨i,j,_,hpij⟩ := Finset.card_eq_two.mp hp
  let v := cut i (cut j f)
  have spec (s : Finset ι) :
      fourierCoeff v s = if p ⊆ s then fourierCoeff f s else 0 := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [v, cut_coeff, hpij, Finset.insert_subset_iff, hi, hj]
  have grid (x : Cube ι) : v x = 0 ∨ (1:ℝ)/4 ≤ (v x)^2 := by
    rcases hf x with h₀ | h₀ <;>
      rcases hf (flip j x) with h₁ | h₁ <;>
      rcases hf (flip i x) with h₂ | h₂ <;>
      rcases hf (flip j (flip i x)) with h₃ | h₃ <;>
      norm_num [v, cut, h₀, h₁, h₂, h₃]
  have hav : (1:ℝ)/8 ≤ average (fun x => (v x)^2) := by
    by_cases he : ∃ t, p ⊆ t ∧ fourierCoeff f t ≠ 0 ∧ t ≠ p
    · obtain ⟨t,hpt,ht,htp⟩ := he
      obtain ⟨k,hkt,hkp⟩ : ∃ k ∈ t, k ∉ p := by
        by_contra! h
        exact htp (le_antisymm h hpt)
      have uniq (u : Finset ι) (hpu : p ⊆ u) (hku : k ∈ u)
          (hu : fourierCoeff f u ≠ 0) : insert k p = u := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hku, hpu⟩
        · simpa [hkp, hp] using lim u hpu hu
      have nz : fourierCoeff (cut k v) t ≠ 0 := by
        rwa [cut_coeff, if_pos hkt, spec, if_pos hpt]
      have one (u : Finset ι) (hu : fourierCoeff (cut k v) u ≠ 0) : u = t := by
        rw [cut_coeff] at hu
        by_cases hku : k ∈ u
        · rw [if_pos hku, spec] at hu
          by_cases hpu : p ⊆ u
          · rw [if_pos hpu] at hu
            exact (uniq u hpu hku hu).symm.trans (uniq t hpt hkt ht)
          · simp [hpu] at hu
        · simp [hku] at hu
      apply paired_energy k
      intro x
      rcases grid x with hx | hx
      · rcases grid (flip k x) with hy | hy
        · exact (pure_ne_zero nz one x (by simp [cut, hx, hy])).elim
        · nlinarith only [hy, sq_nonneg (v x)]
      · nlinarith only [hx, sq_nonneg (v (flip k x))]
    · obtain ⟨t,hpt,ht⟩ := hit
      have htp : t = p := by
        by_contra hn
        exact he ⟨t,hpt,ht,hn⟩
      subst t
      have nz : fourierCoeff v p ≠ 0 := by simpa [spec] using ht
      have one (u : Finset ι) (hu : fourierCoeff v u ≠ 0) : u = p := by
        rw [spec] at hu
        by_cases hpu : p ⊆ u
        · rw [if_pos hpu] at hu
          by_contra hn
          exact he ⟨u,hpu,hu,hn⟩
        · simp [hpu] at hu
      apply paired_energy i
      intro x
      have hx := (grid x).resolve_left (pure_ne_zero nz one x)
      nlinarith only [hx, sq_nonneg (v (flip i x))]
  calc
    _ ≤ average (fun x => (v x)^2) := hav
    _ = ∑ s, (fourierCoeff v s)^2 := (energy v).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : p ⊆ s <;> simp [spec, h]

theorem four_heavy_missing_pair (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9 * (s ∩ H).card + 4 * (s \ H).card ≤ 22)
    (r : ι → ℝ) (hr : (∑ i, (r i)^2) ≤ 68)
    (gain : 17 < (∑ i, fourierCoeff f {i} * r i)^2) :
    ∃ p ∈ H.powersetCard 2, ∀ s, p ⊆ s → fourierCoeff f s = 0 := by
  classical
  by_contra! hall
  let T := H.powersetCard 2
  let a (s : Finset ι) := (fourierCoeff f s)^2
  have shape (s : Finset ι) (hn : fourierCoeff f s ≠ 0) :
      (s ∩ H).card ≤ 2 ∧ (2 ≤ (s ∩ H).card → s.card ≤ 3) := by
    have hd : (s \ H).card = s.card - (s ∩ H).card := by
      rw [Finset.card_sdiff, Finset.inter_comm H s]
    have hle : (s ∩ H).card ≤ s.card :=
      Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).1)
    have hc := cap s hn
    omega
  have sub (p s : Finset ι) (hp : p ∈ T) (hps : p ⊆ s) : p ⊆ s ∩ H :=
    fun _ hi => Finset.mem_inter.mpr ⟨hps hi, (Finset.mem_powersetCard.mp hp).1 hi⟩
  have two (p : Finset ι) (hp : p ∈ T) : p.card = 2 :=
    (Finset.mem_powersetCard.mp hp).2
  have row (p : Finset ι) (hp : p ∈ T) :
      (1:ℝ)/8 ≤ ∑ s : Finset ι, if p ⊆ s then a s else 0 := by
    apply pair_energy f hf p (two p hp) _ (hall p hp)
    intro s hps hs
    apply (shape s hs).2
    simpa only [two p hp] using Finset.card_le_card (sub p s hp hps)
  have point (s : Finset ι) :
      (if s.card = 1 then a s else 0) +
        (∑ p ∈ T, if p ⊆ s then a s else 0) ≤ a s := by
    by_cases hz : fourierCoeff f s = 0
    · simp [a, hz]
    by_cases he : ∃ p ∈ T, p ⊆ s
    · obtain ⟨p,hp,hps⟩ := he
      have unique (q : Finset ι) (hq : q ∈ T) (hqs : q ⊆ s) : q = s ∩ H :=
        Finset.eq_of_subset_of_card_le (sub q s hq hqs)
          (by simpa only [two q hq] using (shape s hz).1)
      have hs1 : s.card ≠ 1 := by
        have hle := Finset.card_le_card hps
        rw [two p hp] at hle
        omega
      rw [if_neg hs1, zero_add, Finset.sum_eq_single p]
      · simp [hps]
      · intro q hq hqp
        exact if_neg (fun hqs => hqp ((unique q hq hqs).trans (unique p hp hps).symm))
      · exact fun hn => (hn hp).elim
    · have hzero : (∑ p ∈ T, if p ⊆ s then a s else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact if_neg (fun hps => he ⟨p,hp,hps⟩)
      rw [hzero, add_zero]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have sing : (∑ i : ι, a {i}) =
      ∑ s : Finset ι, if s.card = 1 then a s else 0 := by
    calc
      _ = ∑ i : ι, ∑ s : Finset ι, if s = {i} then a s else 0 := by simp
      _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then a s else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s.card = 1
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
          simp
        · have hi (i : ι) : s ≠ {i} := by rintro rfl; simp at h
          simp [hi,h]
  have total : (∑ s, a s) = 1 := by
    have hsq (x : Cube ι) : (f x)^2 = 1 := by
      rcases hf x with h | h <;> norm_num [h]
    have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
    change (∑ s, (fourierCoeff f s)^2) = 1
    rw [energy]
    simp [average, hsq, hc]
  have hcard : T.card = 6 := by
    norm_num [T, Finset.card_powersetCard, hH, Nat.choose]
  have lb := Finset.sum_le_sum row
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at lb
  have swap : (∑ p ∈ T, ∑ s : Finset ι, if p ⊆ s then a s else 0) =
      ∑ s : Finset ι, ∑ p ∈ T, if p ⊆ s then a s else 0 := Finset.sum_comm
  rw [swap] at lb
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun s _ => point s)
  rw [Finset.sum_add_distrib, ← sing, total] at hb
  have hlin : (∑ i : ι, a {i}) ≤ 1/4 := by linarith
  let z := ∑ i, fourierCoeff f {i} * r i
  have hn : 0 ≤ ∑ i, (r i - 4*z*fourierCoeff f {i})^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have term (i : ι) : (r i - 4*z*fourierCoeff f {i})^2 =
      (r i)^2 - (8*z)*(fourierCoeff f {i} * r i) + (16*z^2)*a {i} := by
    dsimp only [a]
    ring
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  change 0 ≤ (∑ i, (r i)^2) - (8*z)*z + (16*z^2)*(∑ i, a {i}) at hn
  change 17 < z^2 at gain
  nlinarith only [hn, hr, gain, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hlin)]

private def tog (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem tog_char (i : ι) (s : Finset ι) (x : Cube ι) :
    character (tog i s) x = sign (x i) * character s x := by
  have ins (t : Finset ι) (ht : i ∉ t) :
      character (insert i t) x = sign (x i) * character t x := by
    simp [character, ht]
  by_cases hi : i ∈ s
  · have h := ins (s.erase i) (by simp)
    rw [Finset.insert_erase hi] at h
    rw [tog, if_pos hi, h, ← mul_assoc]
    cases e : x i <;> norm_num [sign, e]
  · simpa only [tog, if_neg hi] using ins s hi

private def diag (i j : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if x i = x j then f x else f (flip i x)

private theorem diag_raw (f : Cube ι → ℝ) (i j : ι) (s : Finset ι) :
    fourierCoeff (diag i j f) s =
      fourierCoeff f s - fourierCoeff (cut i f) s +
      fourierCoeff (cut i f) (tog i (tog j s)) := by
  have point (x : Cube ι) :
      diag i j f x * character s x =
        f x * character s x - cut i f x * character s x +
        cut i f x * character (tog i (tog j s)) x := by
    rw [tog_char, tog_char]
    cases hx : x i <;> cases hy : x j <;>
      simp [diag, hx, hy, sign, cut] <;> ring
  simp only [coeff_eq, average, point, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub]

private theorem diag_coeff (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j)
    (miss : ∀ s, i ∈ s → j ∈ s → fourierCoeff f s = 0) (s : Finset ι) :
    fourierCoeff (diag i j f) s = if i ∈ s then 0 else
      fourierCoeff f s + if j ∈ s then fourierCoeff f (insert i (s.erase j)) else 0 := by
  rw [diag_raw, cut_coeff, cut_coeff]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [tog, hi, hj, hij, Finset.mem_erase]
  · simp [tog, hi, hj, hij]
  · simp [tog, hi, hj, hij, Finset.mem_erase]
  · have hz := miss (insert i (insert j s)) (by simp) (by simp)
    simp [tog, hi, hj, hij, hz]

theorem compress_missing_pair (f : Cube ι → ℝ) (hf : IsBoolean f)
    {i j : ι} (hij : i ≠ j) (miss : ∀ s, i ∈ s → j ∈ s → fourierCoeff f s = 0)
    (r c : ι → ℝ) (hr : r i = r j) (hc : c i = c j) (D : ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ k ∈ s, c k) ≤ D) :
    ∃ g : Cube ι → ℝ, IsBoolean g ∧
      (∀ s, i ∈ s → fourierCoeff g s = 0) ∧
      (∀ s, fourierCoeff g s ≠ 0 → (∑ k ∈ s, c k) ≤ D) ∧
      (∑ k, fourierCoeff g {k} * r k) = ∑ k, fourierCoeff f {k} * r k := by
  refine ⟨diag i j f, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x i = x j
    · simpa [diag, h] using hf x
    · simpa [diag, h] using hf (flip i x)
  · intro s hs
    simp [diag_coeff f hij miss, hs]
  · intro s hs
    by_cases hi : i ∈ s
    · exact (hs (by simp [diag_coeff f hij miss, hi])).elim
    by_cases hz : fourierCoeff f s = 0
    · by_cases hj : j ∈ s
      · have ht : fourierCoeff f (insert i (s.erase j)) ≠ 0 := by
          simpa only [diag_coeff f hij miss, if_neg hi, if_pos hj, hz, zero_add] using hs
        have hn : i ∉ s.erase j := by simp [hi]
        have he : (∑ k ∈ insert i (s.erase j), c k) = ∑ k ∈ s, c k := by
          rw [Finset.sum_insert hn, hc, add_comm, Finset.sum_erase_add s c hj]
        rw [← he]
        exact cap _ ht
      · exact (hs (by simp [diag_coeff f hij miss, hi, hj, hz])).elim
    · exact cap s hz
  · have term (k : ι) : fourierCoeff (diag i j f) {k} * r k =
        (if k = i then 0 else fourierCoeff f {k} * r k) +
        (if k = j then fourierCoeff f {i} * r i else 0) := by
      by_cases h : k = i
      · subst k
        simp [diag_coeff f hij miss, hij]
      by_cases h' : k = j
      · subst k
        simp [diag_coeff f hij miss, hij, hij.symm, hr, add_mul]
      · simp [diag_coeff f hij miss, h, Ne.symm h, h', Ne.symm h']
    calc
      _ = (∑ k : ι, if k = i then 0 else fourierCoeff f {k} * r k) +
            fourierCoeff f {i} * r i := by simp [term, Finset.sum_add_distrib]
      _ = ∑ k : ι, ((if k = i then 0 else fourierCoeff f {k} * r k) +
            if k = i then fourierCoeff f {i} * r i else 0) := by
        simp [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = i <;> simp [h]

private noncomputable def draw : ℕ → Finset ι → (Cube ι → ℝ) → Cube ι → ℝ
  | 0, _, f, x => f x
  | k+1, B, f, x => (∑ i ∈ B, draw k (B.erase i) f (flip i x)) / B.card

private def moment : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | k+1, n, a =>
    (((n-a : ℕ) : ℚ) * moment k (n-1) a -
      (a : ℚ) * moment k (n-1) (a-1)) / n

private theorem count_split (B s : Finset ι) (u v : ℝ) :
    (∑ i ∈ B, if i ∈ s then u else v) =
      ((B ∩ s).card : ℝ)*u + ((B.card-(B ∩ s).card : ℕ) : ℝ)*v := by
  have h₁ : B.filter (fun i => i ∈ s) = B ∩ s := by ext; simp
  have h₂ : B.filter (fun i => i ∉ s) = B \ s := by ext; simp
  calc
    _ = (∑ _i ∈ B.filter (fun i => i ∈ s), u) +
        ∑ _i ∈ B.filter (fun i => i ∉ s), v := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = _ := by simp [h₁, h₂, Finset.card_sdiff, Finset.inter_comm s B]

private theorem draw_exp (c : Finset ι → ℝ) (k : ℕ) (B : Finset ι) (x : Cube ι) :
    draw k B (fun y => ∑ s, c s * character s y) x =
      ∑ s, c s * (moment k B.card (B ∩ s).card : ℝ) * character s x := by
  induction k generalizing B x with
  | zero => simp [draw, moment]
  | succ k ih =>
    simp only [draw, ih]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    let a := (B ∩ s).card
    let n := B.card
    let U := c s * (moment k (n-1) (a-1) : ℝ) * (-character s x)
    let V := c s * (moment k (n-1) a : ℝ) * character s x
    have step (i : ι) (hi : i ∈ B) :
        c s * (moment k (B.erase i).card ((B.erase i) ∩ s).card : ℝ) *
          character s (flip i x) = if i ∈ s then U else V := by
      have he : B.erase i ∩ s = (B ∩ s).erase i := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [he, Finset.card_erase_of_mem hi, flip_char]
      by_cases hs : i ∈ s
      · simp [hs, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hs⟩), U, n, a]
      · have hn : i ∉ B ∩ s := fun h => hs (Finset.mem_inter.mp h).2
        simp [hs, Finset.erase_eq_of_notMem hn, V, n, a]
    rw [Finset.sum_congr rfl step, count_split]
    dsimp only [U, V, n, a]
    simp only [moment, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
    ring

private theorem draw_bounds (f : Cube ι → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (k : ℕ) (B : Finset ι) (x : Cube ι) :
    -1 ≤ draw k B f x ∧ draw k B f x ≤ 1 := by
  induction k generalizing B x with
  | zero => exact hf x
  | succ k ih =>
    by_cases hz : B.card = 0
    · simp [draw, hz]
    have hn : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hz
    constructor
    · apply (le_div_iff₀ hn).mpr
      calc
        _ = ∑ _i ∈ B, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).1
    · apply (div_le_iff₀ hn).mpr
      calc
        _ ≤ ∑ _i ∈ B, (1 : ℝ) := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).2
        _ = _ := by simp

private def row (k l a b : ℕ) : ℚ :=
  moment k 3 a * moment l 8 b * (1 - (-1)^(a+b)) / 2

private def dual (a b : ℕ) : ℚ :=
  56 * row 0 3 a b + 24 * row 1 1 a b + 42 * row 1 2 a b +
  3 * row 2 0 a b + 7 * row 0 4 a b

private theorem dual_check :
    ∀ a : Fin 4, ∀ b : Fin 9, 9*a.val + 4*b.val ≤ 22 →
      dual a.val b.val =
        (if a.val+b.val = 1 then (28 : ℚ)*(3*(a.val : ℚ)+2*(b.val : ℚ)) else 0) := by
  decide +kernel

private theorem singles (f : Cube ι → ℝ) (B : Finset ι) :
    (∑ i ∈ B, fourierCoeff f {i}) =
      ∑ s : Finset ι, if s.card = 1 then ((B ∩ s).card : ℝ)*fourierCoeff f s else 0 := by
  classical
  calc
    _ = ∑ i ∈ B, ∑ s : Finset ι, if s = {i} then fourierCoeff f s else 0 := by simp
    _ = ∑ s : Finset ι, ∑ i ∈ B, if s = {i} then fourierCoeff f s else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
        by_cases hj : j ∈ B
        · have hb : B ∩ {j} = {j} := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
        · have hb : B ∩ {j} = ∅ := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
      · have hn (i : ι) : s ≠ {i} := by rintro rfl; simp at h
        simp [h, hn]

theorem three_eight_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H L : Finset ι) (hH : H.card = 3) (hL : L.card = 8)
    (shape : ∀ s, fourierCoeff f s ≠ 0 →
      s.card = (H ∩ s).card + (L ∩ s).card ∧
      9*(H ∩ s).card + 4*(L ∩ s).card ≤ 22) :
    3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i}) ≤ 33/7 := by
  classical
  let c := fourierCoeff f
  let A (s : Finset ι) := (H ∩ s).card
  let B (s : Finset ι) := (L ∩ s).card
  let D (k l : ℕ) (x : Cube ι) := draw k H (draw l L f) x
  let M (k l : ℕ) := (D k l (fun _ => false) - D k l (fun _ => true))/2
  have hf' (x : Cube ι) : -1 ≤ f x ∧ f x ≤ 1 := by
    rcases hf x with h | h <;> norm_num [h]
  have upper (k l : ℕ) : M k l ≤ 1 := by
    have h := draw_bounds (draw l L f) (draw_bounds f hf' l L) k H
    dsimp only [M,D]
    linarith only [(h (fun _ => false)).2, (h (fun _ => true)).1]
  have inn (l : ℕ) : draw l L f =
      fun x => ∑ s, (c s * (moment l 8 (B s) : ℝ)) * character s x := by
    have eq : f = fun y => ∑ s, c s * character s y := funext fun y => (reconstruct f y).symm
    conv_lhs => rw [eq]
    funext x
    simpa only [hL] using draw_exp c l L x
  have expansion (k l : ℕ) (x : Cube ι) :
      D k l x = ∑ s, ((c s * (moment l 8 (B s) : ℝ)) *
        (moment k 3 (A s) : ℝ)) * character s x := by
    dsimp only [D]
    rw [inn, draw_exp, hH]
  have shell (k l : ℕ) : M k l =
      ∑ s, c s * (row k l (A s) (B s) : ℝ) := by
    dsimp only [M]
    rw [expansion, expansion, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · simp [hz]
    · have h := (shape s hz).1
      simp [character, sign, row, h, A, B] <;> ring
  have certificate :
      56*M 0 3 + 24*M 1 1 + 42*M 1 2 + 3*M 2 0 + 7*M 0 4 =
      28*(3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i})) := by
    rw [singles f H, singles f L]
    simp only [shell, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · change fourierCoeff f s = 0 at hz
      simp [c, hz]
    have hs := shape s hz
    have ha : A s ≤ 3 := hH ▸ Finset.card_le_card (Finset.inter_subset_left : H ∩ s ⊆ H)
    have hb : B s ≤ 8 := hL ▸ Finset.card_le_card (Finset.inter_subset_left : L ∩ s ⊆ L)
    let a : Fin 4 := ⟨A s, by omega⟩
    let b : Fin 9 := ⟨B s, by omega⟩
    have hd := dual_check a b hs.2
    change dual (A s) (B s) =
      (if A s + B s = 1 then (28:ℚ)*(3*(A s : ℚ)+2*(B s : ℚ)) else 0) at hd
    have hc : s.card = A s + B s := hs.1
    by_cases he : A s + B s = 1
    · rw [if_pos he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hd'
      simp only [hc, he, if_true]
      dsimp only [A, B, c] at *
      linear_combination (fourierCoeff f s) * hd'
    · rw [if_neg he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero] at hd'
      simp only [hc, if_neg he, mul_zero, add_zero]
      linear_combination (c s) * hd'
  linarith only [certificate, upper 0 3, upper 1 1, upper 1 2, upper 2 0, upper 0 4]

private theorem split_gain (a : ι → ℝ) (H : Finset ι) :
    (∑ i, a i * (if i ∈ H then 3 else 2)) =
      3 * (∑ i ∈ H, a i) + 2 * ∑ i ∈ Finset.univ \ H, a i := by
  let r (i : ι) : ℝ := if i ∈ H then 3 else 2
  have h := Finset.sum_sdiff (f := fun i => a i * r i) (Finset.subset_univ H)
  have h₁ : (∑ i ∈ H, a i * r i) = 3 * (∑ i ∈ H, a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [r, hi, mul_comm]
  have h₂ : (∑ i ∈ Finset.univ \ H, a i * r i) = 2 * (∑ i ∈ Finset.univ \ H, a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [r, (Finset.mem_sdiff.mp hi).2, mul_comm]
  change (∑ i, a i * r i) = _
  rw [← h, h₁, h₂, add_comm]

theorem four_eight_shell_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4) (hL : (Finset.univ \ H).card = 8)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9*(s ∩ H).card + 4*(s \ H).card ≤ 22) :
    3*(∑ k ∈ H, fourierCoeff f {k}) +
      2*(∑ k ∈ Finset.univ \ H, fourierCoeff f {k}) ≤ 33/7 := by
  classical
  let r (i : ι) : ℝ := if i ∈ H then 3 else 2
  let c (i : ι) : ℝ := if i ∈ H then 9 else 4
  have cost (s : Finset ι) : (∑ i ∈ s, c i) =
      ((9*(s ∩ H).card + 4*(s \ H).card : ℕ) : ℝ) := by
    dsimp only [c]
    rw [count_split, Finset.card_sdiff, Finset.inter_comm H s]
    push_cast <;> ring
  have rc (i : ι) : (r i)^2 = c i := by
    by_cases h : i ∈ H <;> norm_num [r,c,h]
  have hr : (∑ i, (r i)^2) ≤ 68 := by
    simp only [rc, cost, Finset.univ_inter, hH, hL]
    norm_num
  have costcap (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : (∑ k ∈ s, c k) ≤ 22 := by
    rw [cost]
    exact_mod_cast cap s hs
  have obj (g : Cube ι → ℝ) := split_gain (fun k => fourierCoeff g {k}) H
  by_contra! bad
  let z := ∑ i, fourierCoeff f {i} * r i
  have hz : 33/7 < z := (obj f).symm ▸ bad
  have h17 : 17 < z^2 := by nlinarith only [hz, sq_nonneg (z - 33/7)]
  obtain ⟨p,hp,hmiss⟩ := four_heavy_missing_pair f hf H hH cap r hr h17
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hcard
  have hi : i ∈ H := hsub (by simp [hpair])
  have hj : j ∈ H := hsub (by simp [hpair])
  have miss (s : Finset ι) (his : i ∈ s) (hjs : j ∈ s) : fourierCoeff f s = 0 :=
    hmiss s (by simp [hpair, Finset.insert_subset_iff, his, hjs])
  obtain ⟨g,hg,hfree,hcost,hobj⟩ := compress_missing_pair f hf hij miss r c
    (by simp [r,hi,hj]) (by simp [c,hi,hj]) 22 costcap
  have hh : (H.erase i).card = 3 := by rw [Finset.card_erase_of_mem hi,hH]
  have shape (s : Finset ι) (hn : fourierCoeff g s ≠ 0) :
      s.card = (H.erase i ∩ s).card + ((Finset.univ \ H) ∩ s).card ∧
      9*(H.erase i ∩ s).card + 4*((Finset.univ \ H) ∩ s).card ≤ 22 := by
    have hni : i ∉ s := fun h => hn (hfree s h)
    have he : H.erase i ∩ s = s ∩ H := by
      ext k
      by_cases hk : k = i <;> simp [hk, hni, and_comm]
    have hl : (Finset.univ \ H) ∩ s = s \ H := by ext; simp [and_comm]
    rw [he,hl]
    constructor
    · rw [Finset.card_sdiff, Finset.inter_comm H s]
      have := Finset.card_le_card (Finset.inter_subset_left : s ∩ H ⊆ s)
      omega
    · have ht := hcost s hn
      rw [cost] at ht
      exact_mod_cast ht
  have hb := three_eight_bound g hg (H.erase i) (Finset.univ \ H) hh hL shape
  have hsum : (∑ k ∈ H.erase i, fourierCoeff g {k}) = ∑ k ∈ H, fourierCoeff g {k} := by
    simpa [hfree {i} (by simp)] using
      Finset.sum_erase_add H (fun k => fourierCoeff g {k}) hi
  rw [hsum, ← obj g] at hb
  exact (not_lt_of_ge hb) (hobj.symm ▸ hz)

private def Zval (x : ℝ) : Prop := ∃ m : ℤ, x = m

private theorem zsum {α : Type*} (s : Finset α) (v : α → ℝ)
    (hv : ∀ i ∈ s, Zval (v i)) : Zval (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := hv i (by simp)
    obtain ⟨n,hn⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    exact ⟨m+n, by rw [Finset.sum_insert hi, hm, hn, Int.cast_add]⟩

private theorem char_point (s t : Finset ι) :
    character s (QuarticSV.point t) =
      ∑ u ∈ t.powerset, if u ⊆ s then (-2:ℝ)^u.card else 0 := by
  have h : character s (QuarticSV.point t) = (QuarticSV.wal s (QuarticSV.point t) : ℝ) := by
    unfold character QuarticSV.wal
    rw [Int.cast_prod]
    calc
      _ = ∏ i ∈ s, ((QuarticSV.bitWeight s i (QuarticSV.point t i) : ℤ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        cases e : QuarticSV.point t i <;> simp [QuarticSV.bitWeight, sign, hi, e]
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ s)
        intro i _ hi
        simp [QuarticSV.bitWeight, hi]
  rw [h, QuarticSV.wal_point, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u ⊆ s <;> simp [h]

private theorem quintic_grid (f : Cube ι → ℝ) (hf : IsBoolean f)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → s.card ≤ 5) (p : Finset ι) (hp : p ≠ ∅) :
    Zval (16 * fourierCoeff f p) := by
  classical
  let c := fourierCoeff f
  let U (t : Finset ι) := ∑ s : Finset ι, if t ⊆ s then c s else 0
  let v (t : Finset ι) := ((-2:ℝ)^t.card * U t + if t = ∅ then 1 else 0)/2
  have ev (t : Finset ι) :
      (∑ u ∈ t.powerset, (-2:ℝ)^u.card * U u) = f (QuarticSV.point t) := by
    rw [← reconstruct f (QuarticSV.point t)]
    simp only [char_point, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := t.powerset)]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [U]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : u ⊆ s <;> simp [h,c,mul_comm]
  have vz (t : Finset ι) : Zval (∑ u ∈ t.powerset, v u) := by
    have he : (∑ u ∈ t.powerset, v u) = (f (QuarticSV.point t)+1)/2 := by
      simp only [v, ← Finset.sum_div, Finset.sum_add_distrib, ev]
      simp
    rw [he]
    rcases hf (QuarticSV.point t) with h | h
    · exact ⟨0, by norm_num [h]⟩
    · exact ⟨1, by norm_num [h]⟩
  have vi (t : Finset ι) : Zval (v t) := by
    induction t using Finset.strongInductionOn
    rename_i t ih
    have ht : t ∈ t.powerset := Finset.mem_powerset.mpr (by rfl)
    obtain ⟨m,hm⟩ := vz t
    obtain ⟨n,hn⟩ := zsum (t.powerset.erase t) v (by
      intro u hu
      obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hu
      exact ih u (lt_of_le_of_ne (Finset.mem_powerset.mp hs) hne))
    refine ⟨m-n, ?_⟩
    rw [Int.cast_sub]
    linarith only [hm, hn, Finset.sum_erase_add t.powerset v ht]
  have ui (t : Finset ι) (ht : t ≠ ∅) : Zval (16 * U t) := by
    by_cases hle : t.card ≤ 5
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      obtain ⟨m,hm⟩ := vi t
      simp only [v, if_neg ht, add_zero] at hm
      have hcases : t.card=1 ∨ t.card=2 ∨ t.card=3 ∨ t.card=4 ∨ t.card=5 := by omega
      rcases hcases with h|h|h|h|h
      · refine ⟨-16*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨8*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨-4*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨2*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨-m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
    · have he : U t = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : t ⊆ s
        · rw [if_pos hs]
          by_contra hn
          exact hle ((Finset.card_le_card hs).trans (cap s hn))
        · exact if_neg hs
      exact ⟨0, by simp [he]⟩
  let T (t : Finset ι) := Finset.univ.filter (fun s : Finset ι => t ⊆ s)
  have zz (m : ℕ) : ∀ t : Finset ι, Fintype.card ι - t.card = m →
      t ≠ ∅ → Zval (16 * c t) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t htm ht
      have he : (∑ s ∈ T t, 16*c s) = 16*U t := by
        simp [T, U, Finset.sum_filter, Finset.mul_sum, mul_ite]
      have htt : t ∈ T t := by simp [T]
      obtain ⟨q,hq⟩ := ui t ht
      obtain ⟨n,hn⟩ := zsum ((T t).erase t) (fun s => 16*c s) (by
        intro s hs
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hs
        have hts := (Finset.mem_filter.mp hmem).2
        change t ⊆ s at hts
        have hc := Finset.card_lt_card (lt_of_le_of_ne hts (Ne.symm hne))
        have hu := Finset.card_le_univ s
        apply ih (Fintype.card ι - s.card) (by omega) s rfl
        intro h
        subst s
        exact ht (by simpa using hts))
      refine ⟨q-n, ?_⟩
      rw [Int.cast_sub]
      linarith only [he, hq, hn, Finset.sum_erase_add (T t) (fun s => 16*c s) htt]
  exact zz _ p rfl hp

-- No Boolean table, symmetric or otherwise, realizes the proposed weighted win.
theorem four_eight_no_hit (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4) (hL : (Finset.univ \ H).card = 8)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9*(s ∩ H).card + 4*(s \ H).card ≤ 22) :
    3*(∑ k ∈ H, fourierCoeff f {k}) +
      2*(∑ k ∈ Finset.univ \ H, fourierCoeff f {k}) ≤ 75/16 := by
  have hd (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : s.card ≤ 5 := by
    have h := cap s hs
    rw [Finset.card_sdiff, Finset.inter_comm H s] at h
    have := Finset.card_le_card (Finset.inter_subset_left : s ∩ H ⊆ s)
    omega
  have grid (s : Finset ι) : Zval (16 * ∑ i ∈ s, fourierCoeff f {i}) := by
    rw [Finset.mul_sum]
    exact zsum s _ (fun i _ => quintic_grid f hf hd {i} (by simp))
  obtain ⟨m,hm⟩ := grid H
  obtain ⟨n,hn⟩ := grid (Finset.univ \ H)
  have hb := four_eight_shell_bound f hf H hH hL cap
  have hlt : ((3*m+2*n : ℤ) : ℝ) < 76 := by
    push_cast
    linarith only [hm,hn,hb]
  have hlt' : 3*m+2*n < 76 := by exact_mod_cast hlt
  have hle : 3*m+2*n ≤ 75 := by omega
  have hle' : ((3*m+2*n : ℤ) : ℝ) ≤ 75 := by exact_mod_cast hle
  push_cast at hle'
  linarith only [hm,hn,hle']

end PackedFold



end Problem
