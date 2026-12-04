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

namespace PivotAntichain

open Polynomial
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem normalized {κ : Type*} [Fintype κ] [J : Fintype (Cube κ)]
    (f : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff f s = @average _ J (fun x => f x * character s x) := by
  have swap (I : Fintype (Cube κ)) :
      @average _ I (fun x => f x * character s x) =
      @average _ J (fun x => f x * character s x) := by
    rw [Subsingleton.elim I J]
  unfold fourierCoeff
  exact swap _

private theorem coeff_test {κ : Type*} [Fintype κ] [J : Fintype (Cube κ)]
    (f : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff f s ≠ 0 ↔ (∑ x, f x * character s x) ≠ 0 := by
  rw [normalized (J := J), average]
  have hc : (Fintype.card (Cube κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube κ)).ne'
  simp [hc]

private def fiber (x : Cube ι) (b : Bool) : Finset ι :=
  Finset.univ.filter (fun i => x i = b)

private noncomputable def kernelPoly (f : Cube ι → ℝ) (z : ι → ℝ[X]) : ℝ[X] :=
  ∑ x, C (f x) * ∏ i, (1 + C (sign (x i)) * z i)

private theorem kernel_expansion (f : Cube ι → ℝ) (z : ι → ℝ[X]) :
    kernelPoly f z = ∑ s : Finset ι,
      C (∑ x, f x * character s x) * ∏ i ∈ s, z i := by
  classical
  calc
    _ = ∑ x : Cube ι, ∑ s : Finset ι,
        (C (f x) * ∏ i ∈ s, C (sign (x i))) * ∏ i ∈ s, z i := by
      simp [kernelPoly, Finset.prod_one_add, Finset.prod_mul_distrib,
        Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [character, map_sum, map_prod, Finset.sum_mul]

private theorem kernel_degree (f : Cube ι → ℝ) (z : ι → ℝ[X])
    (hz : ∀ i, (z i).natDegree ≤ 1) :
    (kernelPoly f z).natDegree ≤ fourierDegree f := by
  classical
  have hp (s : Finset ι) : (∏ i ∈ s, z i).natDegree ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      calc
        _ ≤ (z i).natDegree + (∏ j ∈ s, z j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (insert i s).card := by
          simpa [hi, Nat.add_comm] using Nat.add_le_add (hz i) ih
  let G (s : Finset ι) : ℝ[X] :=
    C (∑ x, f x * character s x) * ∏ i ∈ s, z i
  have term (s : Finset ι) : (G s).natDegree ≤ fourierDegree f := by
    by_cases ha : (∑ x, f x * character s x) = 0
    · simp only [G, ha, map_zero, zero_mul, Polynomial.natDegree_zero, Nat.zero_le]
    have hdeg : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coeff_test f s).2 ha⟩
    calc
      _ ≤ (C (∑ x, f x * character s x)).natDegree +
          (∏ i ∈ s, z i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ _ := by simpa only [Polynomial.natDegree_C, zero_add] using (hp s).trans hdeg
  have sums (U : Finset (Finset ι)) :
      (∑ s ∈ U, G s).natDegree ≤ fourierDegree f := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert s U hs ih =>
      rw [Finset.sum_insert hs]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (term s) ih)
  rw [kernel_expansion]
  exact sums Finset.univ

private theorem split_prod (x : Cube ι) (b : Bool) (U V : ℝ[X]) :
    (∏ i, if x i = b then U else V) =
      U ^ (fiber x b).card * V ^ (fiber x (!b)).card := by
  classical
  have hc : (Finset.univ.filter (fun i => x i ≠ b)) = fiber x (!b) := by
    ext i
    cases b <;> cases h : x i <;> simp [fiber, h]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, hc, fiber]

private theorem face_degree (f : Cube ι → ℝ) (x : Cube ι) (b : Bool)
    (hx : f x ≠ 0)
    (iso : ∀ y : Cube ι, (∀ i, x i ≠ b → y i = x i) → f y ≠ 0 → y = x) :
    (fiber x b).card ≤ fourierDegree f := by
  classical
  let z : ι → ℝ[X] := fun i =>
    if x i = b then C (sign b) * (X - 1) else C (sign (x i))
  have hz (i : ι) : (z i).natDegree ≤ 1 := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign] <;> compute_degree
    · simp [z, h]
  have diag (i : ι) : 1 + C (sign (x i)) * z i =
      (if x i = b then (X : ℝ[X]) else 2) := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign]
    · simp only [z, if_neg h]
      cases h' : x i <;> norm_num [sign]
  have off (y : Cube ι) (hy : y ≠ x) :
      C (f y) * (∏ i, (1 + C (sign (y i)) * z i)) = 0 := by
    by_cases h : f y = 0
    · simp [h]
    have bad : ¬ ∀ i, x i ≠ b → y i = x i := fun a => hy (iso y a h)
    push_neg at bad
    obtain ⟨i, hi, hij⟩ := bad
    apply mul_eq_zero.mpr
    right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [z, if_neg hi]
    cases ha : x i <;> cases hb : y i <;> simp [ha, hb, sign] at hij ⊢
  have main : kernelPoly f z =
      C (f x) * (X ^ (fiber x b).card * 2 ^ (fiber x (!b)).card) := by
    unfold kernelPoly
    rw [Finset.sum_eq_single x]
    · simp only [diag, split_prod]
    · exact fun y _ hy => off y hy
    · simp
  have hC : (C (f x) : ℝ[X]) ≠ 0 := by simpa using hx
  have hX : (X : ℝ[X]) ^ (fiber x b).card ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have h2 : (2 : ℝ[X]) ^ (fiber x (!b)).card ≠ 0 := pow_ne_zero _ (by norm_num)
  have H := kernel_degree f z hz
  rw [main, Polynomial.natDegree_mul hC (mul_ne_zero hX h2),
    Polynomial.natDegree_mul hX h2] at H
  simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] at H
  omega

theorem two_ball_degree (f : Cube ι → ℝ) (mass : (∑ x, f x) ≠ 0)
    (a b : ℕ) (support : ∀ x, f x ≠ 0 →
      a ≤ (fiber x true).card ∧ b ≤ (fiber x false).card) :
    a + b ≤ fourierDegree f := by
  classical
  let U : ℝ[X] := 1 - X
  let V : ℝ[X] := 1 + X
  have du : U.natDegree = 1 := by dsimp [U]; compute_degree <;> norm_num
  have dv : V.natDegree = 1 := by dsimp [V]; compute_degree <;> norm_num
  have hu : U ≠ 0 := by intro e; simp [e] at du
  have hv : V ≠ 0 := by intro e; simp [e] at dv
  have prod (x : Cube ι) : (∏ i, (1 + C (sign (x i)) * (X : ℝ[X]))) =
      U ^ (fiber x true).card * V ^ (fiber x false).card := by
    have hc : (Finset.univ.filter (fun i => x i ≠ true)) = fiber x false := by
      ext i
      cases h : x i <;> simp [fiber, h]
    calc
      _ = ∏ i, if x i = true then U else V := by
        apply Finset.prod_congr rfl
        intro i _
        cases h : x i <;> simp [U, V, sign, sub_eq_add_neg]
      _ = _ := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const, hc, fiber]
  let g (x : Cube ι) : ℝ[X] := C (f x) *
    (U ^ ((fiber x true).card - a) * V ^ ((fiber x false).card - b))
  have fact : kernelPoly f (fun _ => X) = (U ^ a * V ^ b) * ∑ x, g x := by
    unfold kernelPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [prod]
    by_cases hx : f x = 0
    · simp [g, hx]
    obtain ⟨ha, hb⟩ := support x hx
    calc
      _ = C (f x) * ((U ^ a * U ^ ((fiber x true).card - a)) *
          (V ^ b * V ^ ((fiber x false).card - b))) := by
        rw [← pow_add, ← pow_add, show a + ((fiber x true).card - a) = _ from
          Nat.add_sub_of_le ha, show b + ((fiber x false).card - b) = _ from
          Nat.add_sub_of_le hb]
      _ = _ := by dsimp only [g]; ac_rfl
  have nonzero : kernelPoly f (fun _ => X) ≠ 0 := by
    intro e
    apply mass
    have H := congrArg (fun p : ℝ[X] => Polynomial.constantCoeff p) e
    simp only [kernelPoly, map_sum, map_mul, map_prod, map_one, map_add, map_zero] at H
    simpa using H
  have hg : (∑ x, g x) ≠ 0 := fun h => nonzero (by rw [fact, h, mul_zero])
  have H := kernel_degree f (fun _ => X) (fun _ => by simp)
  rw [fact, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b hv)) hg,
    Polynomial.natDegree_mul (pow_ne_zero a hu) (pow_ne_zero b hv)] at H
  simp only [Polynomial.natDegree_pow, du, dv, mul_one] at H
  omega

private theorem antichain_degree (f : Cube ι → ℝ) (mass : (∑ x, f x) ≠ 0)
    (anti : ∀ x y, f x ≠ 0 → f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι ≤ 3 * fourierDegree f := by
  classical
  have faces (x : Cube ι) (hx : f x ≠ 0) (b : Bool) :
      (fiber x b).card ≤ fourierDegree f := by
    apply face_degree f x b hx
    intro y fixed hy
    cases b with
    | false =>
      symm
      apply anti x y hx hy
      intro i hi
      exact (fixed i (by simp [hi])).trans hi
    | true =>
      apply anti y x hy hx
      intro i hi
      cases h : x i with
      | true => rfl
      | false =>
        have e := fixed i (by simp [h])
        simp [hi, h] at e
  have count (x : Cube ι) :
      (fiber x true).card + (fiber x false).card = Fintype.card ι := by
    have e : fiber x false = (fiber x true)ᶜ := by
      ext i
      cases h : x i <;> simp [fiber, h]
    rw [e, Finset.card_compl]
    have h := Finset.card_le_univ (fiber x true)
    omega
  let k := Fintype.card ι - fourierDegree f
  have H := two_ball_degree f mass k k (by
    intro x hx
    have ht := faces x hx true
    have hf := faces x hx false
    have hc := count x
    dsimp only [k]
    omega)
  dsimp only [k] at H
  omega

private def put (b : Bool) (x : Cube ι) : Cube (Option ι)
  | none => b
  | some i => x i

noncomputable def pivot (f : Cube (Option ι) → ℝ) (x : Cube ι) : ℝ :=
  f (put false x) - f (put true x)

private def emb (ι : Type*) : ι ↪ Option ι where
  toFun := some
  inj' := fun _ _ h => Option.some.inj h

private theorem lift_degree (f : Cube (Option ι) → ℝ) (s : Finset ι)
    (hs : (∑ x, pivot f x * character s x) ≠ 0) :
    s.card + 1 ≤ fourierDegree f := by
  classical
  let t := insert (none : Option ι) (s.map (emb ι))
  have hn : (none : Option ι) ∉ s.map (emb ι) := by simp [Finset.mem_map, emb]
  let E : (Bool × Cube ι) ≃ Cube (Option ι) :=
    { toFun := fun p => put p.1 p.2
      invFun := fun y => (y none, fun i => y (some i))
      left_inv := by rintro ⟨b, x⟩; rfl
      right_inv := by intro y; funext j; cases j <;> rfl }
  have mark (b : Bool) (x : Cube ι) :
      character t (put b x) = sign b * character s x := by
    simp only [t, character, Finset.prod_insert hn, Finset.prod_map] <;> rfl
  have eqn : (∑ y, f y * character t y) = ∑ x, pivot f x * character s x := by
    calc
      _ = ∑ p : Bool × Cube ι, f (put p.1 p.2) * character t (put p.1 p.2) :=
        (E.sum_comp (fun y => f y * character t y)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [mark, pivot, sign, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib] <;> ring
  have H : t.card ≤ fourierDegree f := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (coeff_test f t).2 (fun h => hs (eqn.symm.trans h))⟩
  simpa [t, hn] using H

theorem degree_of_antichain_pivots (f : Cube (Option ι) → ℝ)
    (mass : (∑ x, pivot f x) ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι + 3 ≤ 3 * fourierDegree f := by
  classical
  have hpos : 1 ≤ fourierDegree f := by
    simpa using lift_degree f ∅ (by simpa [character] using mass)
  have hd : fourierDegree (pivot f) ≤ fourierDegree f - 1 := by
    apply Finset.sup_le
    intro s hs
    have L := lift_degree f s ((coeff_test (pivot f) s).1 (Finset.mem_filter.mp hs).2)
    omega
  have H := antichain_degree (pivot f) mass anti
  omega

private noncomputable def step (g : ℤ → ℝ) (s : ℤ) : ℝ :=
  (g (s+1) + g (s-1)) / 2

private noncomputable def walk : ℕ → (ℤ → ℝ) → ℝ
  | 0, g => g 0
  | n+1, g => walk n (step g)

private noncomputable def down (n : ℕ) (g : ℤ → ℝ) (s : ℤ) : ℝ :=
  ((n : ℝ) + s) * g (s-1) / 2 + ((n : ℝ) - s) * g (s+1) / 2

private noncomputable def mag (s : ℤ) : ℝ := |(s : ℝ)|

private theorem walk_add (n : ℕ) (g h : ℤ → ℝ) :
    walk n (fun s => g s + h s) = walk n g + walk n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    change walk n (step (fun s => g s + h s)) = walk n (step g) + walk n (step h)
    rw [← ih (step g) (step h)]
    congr 1
    funext s
    simp only [step]
    ring

private theorem walk_mul (n : ℕ) (a : ℝ) (g : ℤ → ℝ) :
    walk n (fun s => a * g s) = a * walk n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change walk n (step (fun s => a * g s)) = a * walk n (step g)
    rw [← ih (step g)]
    congr 1
    funext s
    simp only [step]
    ring

private theorem walk_parity (n : ℕ) (g h : ℤ → ℝ)
    (H : ∀ s : ℤ, s % 2 = (n : ℤ) % 2 → g s = h s) :
    walk n g = walk n h := by
  induction n generalizing g h with
  | zero => exact H 0 rfl
  | succ n ih =>
    apply ih
    intro s hs
    unfold step
    rw [H (s+1) (by push_cast; omega), H (s-1) (by push_cast; omega)]

private theorem down_comm (n : ℕ) (g : ℤ → ℝ) :
    step (down (n+1) g) = fun s => down n (step g) s + g s := by
  funext s
  simp [down, step] <;> ring

private theorem walk_down (n : ℕ) (g : ℤ → ℝ) :
    walk (n+1) (down (n+1) g) = ((n : ℝ)+1) * walk n g := by
  induction n generalizing g with
  | zero => norm_num [walk, down, step] <;> ring
  | succ n ih =>
    change walk (n+1) (step (down ((n+1)+1) g)) = _
    rw [down_comm, walk_add, ih]
    simp only [walk, Nat.cast_succ]
    ring

private theorem mag_ids (n : ℕ) (s : ℤ) (hs : s ≠ 0) :
    step mag s = mag s ∧ down n mag s = ((n : ℝ)-1) * mag s := by
  simp only [step, down, mag, Int.cast_add, Int.cast_sub, Int.cast_one]
  rcases lt_or_gt_of_ne hs with h | h
  · have q : (s : ℝ) ≤ -1 := by exact_mod_cast (show s ≤ -1 by omega)
    rw [abs_of_nonpos (show (s : ℝ)+1 ≤ 0 by linarith),
      abs_of_nonpos (show (s : ℝ)-1 ≤ 0 by linarith),
      abs_of_nonpos (show (s : ℝ) ≤ 0 by linarith)]
    constructor <;> ring
  · have q : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    rw [abs_of_nonneg (show 0 ≤ (s : ℝ)+1 by linarith),
      abs_of_nonneg (show 0 ≤ (s : ℝ)-1 by linarith),
      abs_of_nonneg (show 0 ≤ (s : ℝ) by linarith)]
    constructor <;> ring

private theorem even_walk (k : ℕ) :
    walk (2*k+2) mag = walk (2*k+1) mag := by
  change walk (2*k+1) (step mag) = _
  apply walk_parity
  intro s hs
  exact (mag_ids 0 s (by push_cast at hs; omega)).1

private theorem odd_ratio (k : ℕ) :
    (2*(k : ℝ)+2) * walk (2*k+3) mag =
    (2*(k : ℝ)+3) * walk (2*k+1) mag := by
  have H := walk_down (2*k+2) mag
  have eqn : walk (2*k+3) (down (2*k+3) mag) =
      walk (2*k+3) (fun s => (2*(k : ℝ)+2) * mag s) := by
    apply walk_parity
    intro s hs
    have h := (mag_ids (2*k+3) s (by push_cast at hs; omega)).2
    rw [h]
    push_cast
    ring
  change walk (2*k+3) (down (2*k+3) mag) =
    (((2*k+2 : ℕ) : ℝ)+1) * walk (2*k+2) mag at H
  rw [eqn, walk_mul, even_walk k] at H
  push_cast at H
  linarith only [H]

private theorem odd_bound (k : ℕ) :
    3 * (walk (2*k+1) mag)^2 ≤ 2*(2*(k : ℝ)+1)+1 := by
  induction k with
  | zero => norm_num [walk, step, mag]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    push_cast
    have h : ((2*(k : ℝ)+2) * walk (2*k+3) mag)^2 =
        ((2*(k : ℝ)+3) * walk (2*k+1) mag)^2 :=
      congrArg (fun r : ℝ => r^2) (odd_ratio k)
    apply le_of_mul_le_mul_left (a := (2*(k : ℝ)+2)^2) _ (by positivity)
    nlinarith only [h, mul_nonneg (sq_nonneg (2*(k : ℝ)+3)) (sub_nonneg.mpr ih)]

private theorem walk_bound (n : ℕ) : 3 * (walk n mag)^2 ≤ 2*(n : ℝ)+1 := by
  by_cases hn : n = 0
  · subst n; norm_num [walk, mag]
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2*k+1 ∨ n = 2*k+2 :=
    ⟨(n-1)/2, by omega⟩
  · rw [hk]
    push_cast
    exact odd_bound k
  · rw [hk, even_walk]
    push_cast
    linarith only [odd_bound k]

private def spin (b : Bool) : ℤ := if b then -1 else 1

private theorem cast_spin (b : Bool) : ((spin b : ℤ) : ℝ) = sign b := by
  cases b <;> norm_num [spin, sign]

private def weight (S : Finset ι) (x : Cube ι) : ℤ := ∑ i ∈ S, spin (x i)

private def sw (i : ι) (x : Cube ι) : Cube ι :=
  fun j => if j = i then !(x j) else x j

private def toggle (i : ι) : Cube ι ≃ Cube ι where
  toFun := sw i
  invFun := sw i
  left_inv := by intro x; funext j; by_cases h : j = i <;> simp [sw, h]
  right_inv := by intro x; funext j; by_cases h : j = i <;> simp [sw, h]

private theorem raw_step (S : Finset ι) (i : ι) (hi : i ∉ S) (g : ℤ → ℝ) :
    (∑ x, g (weight (insert i S) x)) = ∑ x, step g (weight S x) := by
  classical
  let E := toggle i
  have old (x : Cube ι) : weight S (E x) = weight S x := by
    unfold weight
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    simp [E, toggle, sw, h]
  have ins (x : Cube ι) : weight (insert i S) x = spin (x i) + weight S x := by
    simp [weight, hi]
  have flip_i (x : Cube ι) : E x i = !(x i) := by simp [E, toggle, sw]
  have pair (x : Cube ι) :
      g (weight (insert i S) x) + g (weight (insert i S) (E x)) =
      2 * step g (weight S x) := by
    simp only [ins, old, flip_i]
    cases h : x i <;> simp [spin, step, sub_eq_add_neg, add_comm] <;> ring
  have H : (∑ x, (g (weight (insert i S) x) + g (weight (insert i S) (E x)))) =
      ∑ x, 2 * step g (weight S x) := Finset.sum_congr rfl fun x _ => pair x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    E.sum_comp (fun x => g (weight (insert i S) x))] at H
  linarith only [H]

private theorem raw_walk (S : Finset ι) (g : ℤ → ℝ) :
    (∑ x, g (weight S x)) = (Fintype.card (Cube ι) : ℝ) * walk S.card g := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simp [weight, walk]
  | @insert i S hi ih =>
    rw [raw_step S i hi, ih (step g)]
    simp [hi, walk]

private theorem singleton_le_walk (f : Cube ι → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ walk (Fintype.card ι) mag := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have one (i : ι) : fourierCoeff f {i} = c⁻¹ * ∑ x, f x * sign (x i) := by
    rw [normalized (J := (inferInstance : Fintype (Cube ι))), average]
    simp only [character, Finset.prod_singleton, c]
  calc
    singletonSum f = c⁻¹ * ∑ x, f x * (weight Finset.univ x : ℝ) := by
      unfold singletonSum
      simp only [one, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [weight, ← Finset.mul_sum, cast_spin]
    _ ≤ c⁻¹ * ∑ x : Cube ι, mag (weight Finset.univ x) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
      apply Finset.sum_le_sum
      intro x _
      rcases hf x with h | h
      · simpa [h, mag] using neg_le_abs (weight Finset.univ x : ℝ)
      · simpa [h, mag] using le_abs_self (weight Finset.univ x : ℝ)
    _ = _ := by
      rw [raw_walk]
      change c⁻¹ * (c * _) = _
      simp [← mul_assoc, hc]

theorem singletonSum_le_sqrt_of_antichain_pivots (f : Cube (Option ι) → ℝ)
    (hf : IsBoolean f) (mass : (∑ x, pivot f x) ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  have hd := degree_of_antichain_pivots f mass anti
  have hn : 2 * Fintype.card (Option ι) + 1 ≤ 3 * fourierDegree f := by
    rw [Fintype.card_option]
    omega
  have h : 2*(Fintype.card (Option ι) : ℝ)+1 ≤ 3*(fourierDegree f : ℝ) := by
    exact_mod_cast hn
  have sq : (walk (Fintype.card (Option ι)) mag)^2 ≤ (fourierDegree f : ℝ) := by
    linarith only [walk_bound (Fintype.card (Option ι)), h]
  calc
    _ ≤ walk (Fintype.card (Option ι)) mag := singleton_le_walk f hf
    _ ≤ |walk (Fintype.card (Option ι)) mag| := le_abs_self _
    _ = _ := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt sq

noncomputable def tally (w : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ i, if x i = true then w i else 0

noncomputable def thresholdAt (w : ι → ℝ) (a t : ℝ) (y : Cube (Option ι)) : ℝ :=
  if t ≤ tally w (fun i => y (some i)) + (if y none = true then a else 0)
  then -1 else 1

private theorem tally_gap (w : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (x y : Cube ι) (hxy : ∀ i, x i = true → y i = true) (hne : x ≠ y) :
    tally w x + a ≤ tally w y := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! e
    exact hne (funext e)
  have hxj : x j ≠ true := fun e => hj (e.trans (hxy j e).symm)
  have hyj : y j = true := by
    cases ex : x j <;> cases ey : y j <;> simp_all
  let D (i : ι) := (if y i = true then w i else 0) - (if x i = true then w i else 0)
  have pos (i : ι) : 0 ≤ D i := by
    by_cases e : x i = true
    · simp [D, e, hxy i e]
    · by_cases z : y i = true <;> simp [D, e, z, ha.trans (hw i)]
  have H : D j ≤ ∑ i, D i :=
    Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ j)
  have row : D j = w j := by simp [D, hxj, hyj]
  have total : (∑ i, D i) = tally w y - tally w x := by
    simp only [D, tally, Finset.sum_sub_distrib]
  linarith only [hw j, row, total, H]

theorem sharp_threshold_of_relevant_least_weight (w : ι → ℝ) (a t : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (relevant : ∃ x : Cube ι, tally w x < t ∧ t ≤ tally w x + a) :
    singletonSum (thresholdAt w a t) ≤ Real.sqrt (fourierDegree (thresholdAt w a t)) := by
  classical
  have piv (x : Cube ι) : pivot (thresholdAt w a t) x =
      if tally w x < t ∧ t ≤ tally w x + a then 2 else 0 := by
    by_cases h : t ≤ tally w x
    · have h' : t ≤ tally w x + a := by linarith
      norm_num [pivot, thresholdAt, put, h, h', not_lt.mpr h]
    · have h' : tally w x < t := lt_of_not_ge h
      by_cases k : t ≤ tally w x + a <;>
        norm_num [pivot, thresholdAt, put, h, h', k]
  have active (x : Cube ι) (hx : pivot (thresholdAt w a t) x ≠ 0) :
      tally w x < t ∧ t ≤ tally w x + a := by
    by_contra h
    exact hx (by rw [piv, if_neg h])
  apply singletonSum_le_sqrt_of_antichain_pivots
  · intro y
    unfold thresholdAt
    split_ifs <;> simp
  · obtain ⟨x, hx⟩ := relevant
    apply ne_of_gt
    apply Finset.sum_pos'
    · intro y _
      rw [piv]
      split_ifs <;> norm_num
    · exact ⟨x, Finset.mem_univ _, by rw [piv, if_pos hx]; norm_num⟩
  · intro x y hx hy hxy
    by_contra hne
    exact (not_lt_of_ge ((active x hx).2.trans (tally_gap w a ha hw x y hxy hne)))
      (active y hy).1

end PivotAntichain



end Problem
