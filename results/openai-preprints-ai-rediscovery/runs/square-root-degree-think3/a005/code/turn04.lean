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

namespace BiasPin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def atom (t : Finset ι) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∏ i, if i ∈ t then b i + r i * sign (x i) else 1

noncomputable def table (a : Finset ι → ℝ) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ t, a t * atom t b r x

noncomputable def raw (a : Finset ι → ℝ) : Cube ι → ℝ :=
  table a (fun _ => 0) (fun _ => 1)

noncomputable def gradient (a : Finset ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ t : Finset ι, if i ∈ t then a t * ∏ j ∈ t.erase i, b j else 0

def factor (s t : Finset ι) (i : ι) (b r : ℝ) : ℝ :=
  if i ∈ s then (if i ∈ t then r else 0) else (if i ∈ t then b else 1)

noncomputable def moment (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t, a t * ∏ i, factor s t i (b i) (r i)

private theorem asAvg {α : Type*} [Fintype α] (I : Fintype (Cube α))
    (f : Cube α → ℝ) (s : Finset α) :
    fourierCoeff f s = @average (Cube α) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun J : Fintype (Cube α) =>
    @average (Cube α) J (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem mask_character (s : Finset ι) (x : Cube ι) :
    (∏ i, if i ∈ s then sign (x i) else 1) = character s x := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

set_option maxHeartbeats 3200000 in
private theorem coeff_atom (s t : Finset ι) (b r : ι → ℝ) :
    fourierCoeff (atom t b r) s = ∏ i, factor s t i (b i) (r i) := by
  classical
  have bit (i : ι) :
      (∑ u : Bool, (if i ∈ t then b i + r i * sign u else 1) *
        (if i ∈ s then sign u else 1)) = 2 * factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht, factor, sign] <;> ring
  have H : (∑ x : Cube ι, atom t b r x * character s x) =
      (2 : ℝ)^Fintype.card ι * ∏ i, factor s t i (b i) (r i) := by
    calc
      _ = ∑ x : Cube ι, ∏ i, ((if i ∈ t then b i + r i * sign (x i) else 1) *
          (if i ∈ s then sign (x i) else 1)) := by
        simp only [atom, Finset.prod_mul_distrib, mask_character]
      _ = ∏ i, ∑ u : Bool, ((if i ∈ t then b i + r i * sign u else 1) *
          (if i ∈ s then sign u else 1)) := by rw [Fintype.prod_sum]
      _ = _ := by simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  rw [asAvg (inferInstance : Fintype (Cube ι)) (atom t b r) s]
  dsimp only [average]
  rw [H, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem coeff_table (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    fourierCoeff (table a b r) s = moment a b r s := by
  classical
  calc
    _ = ∑ t, a t * fourierCoeff (atom t b r) s := by
      unfold fourierCoeff average table
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by simp only [moment, coeff_atom]

theorem degree_table (a : Finset ι → ℝ) (b r : ι → ℝ) (d : ℕ)
    (hd : ∀ t, a t ≠ 0 → t.card ≤ d) : fourierDegree (table a b r) ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! big
  apply hn
  rw [coeff_table]
  unfold moment
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  have bad : ∃ i ∈ s, i ∉ t := by
    by_contra! h
    exact (not_le_of_gt big) ((Finset.card_le_card (show s ⊆ t by
      intro i hi
      exact h i hi)).trans (hd t hz))
  obtain ⟨i, his, hit⟩ := bad
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show factor s t i (b i) (r i) = 0 by
    simp [factor, his, hit]), mul_zero]

theorem singleton_moment (a : Finset ι → ℝ) (b r : ι → ℝ) (i : ι) :
    moment a b r {i} = r i * gradient a b i := by
  classical
  unfold moment gradient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let z (j : ι) := factor {i} t j (b j) (r j)
  by_cases hi : i ∈ t
  · have H : (∏ j, z j) = r i * ∏ j ∈ t.erase i, b j := by
      calc
        _ = ∏ j ∈ t, z j := by
          symm
          apply Finset.prod_subset (Finset.subset_univ t)
          intro j _ hj
          have hji : j ≠ i := fun e => hj (e ▸ hi)
          simp [z, factor, hj, hji]
        _ = z i * ∏ j ∈ t.erase i, z j := (Finset.mul_prod_erase t z hi).symm
        _ = _ := by
          rw [show z i = r i by simp [z, factor, hi]]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hj
          simp [z, factor, hne, ht]
    change a t * (∏ j, z j) = _
    rw [H, if_pos hi]
    ring
  · have H : (∏ j, z j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, factor, hi])
    change a t * (∏ j, z j) = _
    rw [H, if_neg hi, mul_zero, mul_zero]

abbrev Ends := Bool × Bool

noncomputable def base (e : Ends) : ℝ := (sign e.1 + sign e.2) / 2
noncomputable def response (e : Ends) : ℝ := (sign e.1 - sign e.2) / 2

noncomputable def prob (b r : ℝ) (e : Ends) : ℝ :=
  (1 + sign e.1 * (b+r)) * (1 + sign e.2 * (b-r)) / 4

private theorem prob_nonneg (b r : ℝ) (h : |b| + |r| ≤ 1) (e : Ends) :
    0 ≤ prob b r e := by
  have H (v : Bool) (x : ℝ) (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : 0 ≤ 1 + sign v * x := by
    cases v <;> simp [sign] <;> linarith
  have hb₁ := neg_abs_le b
  have hb₂ := le_abs_self b
  have hr₁ := neg_abs_le r
  have hr₂ := le_abs_self r
  exact div_nonneg (mul_nonneg (H e.1 _ (by linarith) (by linarith))
    (H e.2 _ (by linarith) (by linarith))) (by norm_num)

private theorem prob_mass (b r : ℝ) : ∑ e : Ends, prob b r e = 1 := by
  simp [Ends, Fintype.sum_prod_type, prob, sign] <;> ring

private theorem prob_base (b r : ℝ) : ∑ e : Ends, prob b r e * base e = b := by
  simp [Ends, Fintype.sum_prod_type, prob, base, sign] <;> ring

private theorem prob_response (b r : ℝ) : ∑ e : Ends, prob b r e * response e = r := by
  simp [Ends, Fintype.sum_prod_type, prob, response, sign] <;> ring

noncomputable def pinned (a : Finset ι → ℝ) (v : ι → Ends) : Cube ι → ℝ :=
  table a (fun i => base (v i)) (fun i => response (v i))

theorem pinned_boolean (a : Finset ι → ℝ) (hb : IsBoolean (raw a)) (v : ι → Ends) :
    IsBoolean (pinned a v) := by
  have act (e : Ends) (u : Bool) :
      base e + response e * sign u = sign (if u then e.2 else e.1) := by
    cases u <;> simp [base, response, sign] <;> ring
  intro x
  let y : Cube ι := fun i => if x i then (v i).2 else (v i).1
  have H : pinned a v x = raw a y := by
    simp only [pinned, raw, table, atom, act, zero_add, one_mul, y]
  rw [H]
  exact hb y

private theorem moment_mix (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    (∑ v : ι → Ends, (∏ i, prob (b i) (r i) (v i)) *
      moment a (fun i => base (v i)) (fun i => response (v i)) s) = moment a b r s := by
  classical
  have localEq (t : Finset ι) (i : ι) :
      (∑ e : Ends, prob (b i) (r i) e * factor s t i (base e) (response e)) =
        factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [factor, hs, ht, prob_mass, prob_base, prob_response]
  unfold moment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = a t * ∑ v : ι → Ends, ∏ i, (prob (b i) (r i) (v i) *
        factor s t i (base (v i)) (response (v i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.prod_mul_distrib]
      ring
    _ = a t * ∏ i, ∑ e : Ends, prob (b i) (r i) e *
        factor s t i (base e) (response e) := by rw [Fintype.prod_sum]
    _ = _ := by simp only [localEq]

theorem realize_direction (a : Finset ι → ℝ) (hb : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d)
    (b r : ι → ℝ) (hr : ∀ i, |b i| + |r i| ≤ 1) :
    ∃ v : ι → Ends, IsBoolean (pinned a v) ∧ fourierDegree (pinned a v) ≤ d ∧
      (∑ i, r i * gradient a b i) ≤ singletonSum (pinned a v) := by
  classical
  let W (v : ι → Ends) := ∏ i, prob (b i) (r i) (v i)
  let score (v : ι → Ends) :=
    ∑ i : ι, moment a (fun j => base (v j)) (fun j => response (v j)) {i}
  have mass : (∑ v, W v) = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum]
    simp [prob_mass]
  have avg : (∑ v, W v * score v) = ∑ i, moment a b r {i} := by
    dsimp only [score, W]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => moment_mix a b r {i}
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Ends))
    score Finset.univ_nonempty
  refine ⟨v, pinned_boolean a hb v, degree_table a _ _ d hd, ?_⟩
  calc
    _ = ∑ i, moment a b r {i} := by simp only [singleton_moment]
    _ = ∑ u, W u * score u := avg.symm
    _ ≤ ∑ u, W u * score v := Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hmax u hu)
        (Finset.prod_nonneg fun i _ => prob_nonneg _ _ (hr i) (u i))
    _ = score v := by rw [← Finset.sum_mul, mass, one_mul]
    _ = singletonSum (pinned a v) := by simp only [score, singletonSum, pinned, coeff_table]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def row (s : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter fun j => (i,j) ∈ s

private noncomputable def rows : Finset (ι × κ) ≃ (ι → Finset κ) where
  toFun := row
  invFun := fun p => Finset.univ.filter fun v => v.2 ∈ p v.1
  left_inv := by intro s; ext ⟨i,j⟩; simp [row]
  right_inv := by intro p; funext i; ext j; simp [row]

noncomputable def slot (t : Finset ι) (i : ι) (c : Finset κ → ℝ) (w : Finset κ) : ℝ :=
  if i ∈ t then c w else if w = ∅ then 1 else 0

noncomputable def plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (s : Finset (ι × κ)) : ℝ :=
  ∑ t, a t * ∏ i, slot t i c (row s i)

private theorem contract (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (K : ι → Finset κ → ℝ) :
    (∑ u : Finset (ι × κ), plug a c u * ∏ i, K i (row u i)) =
      ∑ t, a t * ∏ i, (if i ∈ t then ∑ w, c w * K i w else K i ∅) := by
  classical
  have oneRow (t : Finset ι) (i : ι) :
      (∑ w, slot t i c w * K i w) =
        if i ∈ t then ∑ w, c w * K i w else K i ∅ := by
    by_cases h : i ∈ t <;> simp [slot, h, ite_mul]
  simp only [plug, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : Finset (ι × κ), ∏ i, (slot t i c (row u i) * K i (row u i)) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∑ p : ι → Finset κ, ∏ i, (slot t i c (p i) * K i (p i)) :=
      (rows (ι := ι) (κ := κ)).sum_comp (fun p => ∏ i, (slot t i c (p i) * K i (p i)))
    _ = ∏ i, ∑ w, slot t i c w * K i w := by rw [Fintype.prod_sum]
    _ = _ := by simp only [oneRow]

theorem moment_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (b r : ι × κ → ℝ) (s : Finset (ι × κ)) :
    moment (plug a c) b r s =
      ∑ t, a t * ∏ i, (if i ∈ t then
        moment c (fun j => b (i,j)) (fun j => r (i,j)) (row s i)
        else if row s i = ∅ then 1 else 0) := by
  classical
  let K (i : ι) (w : Finset κ) :=
    ∏ j, factor (row s i) w j (b (i,j)) (r (i,j))
  have sep (u : Finset (ι × κ)) :
      (∏ v, factor s u v (b v) (r v)) = ∏ i, K i (row u i) := by
    rw [Fintype.prod_prod_type]
    simp [K, factor, row]
  have zeroRow (i : ι) : K i ∅ = if row s i = ∅ then 1 else 0 := by
    by_cases h : row s i = ∅
    · simp [K, h, factor]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor, hj])
  calc
    _ = ∑ u, plug a c u * ∏ i, K i (row u i) := by simp only [moment, sep]
    _ = _ := by rw [contract]; simp only [zeroRow, K, moment]

theorem raw_plug_boolean (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (ha : IsBoolean (raw a)) (hc : IsBoolean (raw c)) : IsBoolean (raw (plug a c)) := by
  classical
  intro x
  let K (i : ι) (w : Finset κ) := atom w (fun _ => 0) (fun _ => 1) (fun j => x (i,j))
  let y : Cube ι := fun i => decide (raw c (fun j => x (i,j)) = -1)
  have pick (i : ι) : raw c (fun j => x (i,j)) = sign (y i) := by
    rcases hc (fun j => x (i,j)) with h | h <;> norm_num [y, sign, h]
  have sep (u : Finset (ι × κ)) : atom u (fun _ => 0) (fun _ => 1) x =
      ∏ i, K i (row u i) := by
    simp only [atom, K, Fintype.prod_prod_type, row, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have one (i : ι) : K i ∅ = 1 := by simp [K, atom]
  have val (i : ι) : (∑ w, c w * K i w) = sign (y i) := pick i
  have eq : raw (plug a c) x = raw a y := by
    calc
      _ = ∑ u, plug a c u * ∏ i, K i (row u i) := by simp only [raw, table, sep]
      _ = _ := by rw [contract]; simp only [val, one, raw, table, atom, zero_add, one_mul]
  rw [eq]
  exact ha y

theorem cap_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (d e : ℕ)
    (ha : ∀ t, a t ≠ 0 → t.card ≤ d) (hc : ∀ w, c w ≠ 0 → w.card ≤ e)
    (s : Finset (ι × κ)) (hs : plug a c s ≠ 0) : s.card ≤ d*e := by
  classical
  have count : (∑ i, (row s i).card) = s.card := by
    calc
      _ = ∑ i, ∑ j : κ, if (i,j) ∈ s then 1 else (0 : ℕ) := by simp [row]
      _ = ∑ v : ι × κ, if v ∈ s then 1 else (0 : ℕ) := by rw [Fintype.sum_prod_type]
      _ = _ := by simp
  by_contra! big
  apply hs
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  by_contra nz
  have live (i : ι) : slot t i c (row s i) ≠ 0 := by
    intro hi
    exact nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])
  have each (i : ι) : (row s i).card ≤ if i ∈ t then e else 0 := by
    by_cases h : i ∈ t
    · rw [if_pos h]
      exact hc _ (by simpa [slot, h] using live i)
    · have hrow : row s i = ∅ := by
        by_contra hrow
        exact live i (by simp [slot, h, hrow])
      simp [hrow, h]
  apply (not_le_of_gt big)
  calc
    _ = ∑ i, (row s i).card := count.symm
    _ ≤ ∑ i, if i ∈ t then e else 0 := Finset.sum_le_sum fun i _ => each i
    _ = t.card * e := by simp
    _ ≤ _ := Nat.mul_le_mul_right e (ha t hz)

noncomputable def biasValue (a : Finset ι → ℝ) (b : ℝ) : ℝ :=
  moment a (fun _ => b) (fun _ => 1) ∅

noncomputable def absSlope (a : Finset ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i, |gradient a (fun _ => b) i|

private theorem row_empty (i : ι) : row (∅ : Finset (ι × κ)) i = ∅ := by
  ext j
  simp [row]

private theorem row_single (i k : ι) (j : κ) :
    row {(i,j)} k = if k = i then {j} else ∅ := by
  by_cases h : k = i <;> ext l <;> simp [row, h, Prod.ext_iff]

theorem jet_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (b : ℝ) :
    biasValue (plug a c) b = biasValue a (biasValue c b) ∧
    absSlope (plug a c) b = absSlope a (biasValue c b) * absSlope c b := by
  classical
  constructor
  · change moment (plug a c) _ _ ∅ = _
    rw [moment_plug]
    simp only [row_empty, if_true, biasValue, moment, factor, Finset.notMem_empty,
      if_false]
  · have chain (i : ι) (j : κ) :
        gradient (plug a c) (fun _ => b) (i,j) =
          gradient a (fun _ => biasValue c b) i * gradient c (fun _ => b) j := by
      let g := gradient c (fun _ => b) j
      have h : moment (plug a c) (fun _ => b) (fun _ => 1) {(i,j)} =
          moment a (fun _ => biasValue c b) (fun _ => g) {i} := by
        rw [moment_plug]
        unfold moment
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          by_cases ht : i ∈ t
          · simp only [ht, if_true, row_single, factor, Finset.mem_singleton,
              eq_self, g]
            simpa only [moment, factor, Finset.mem_singleton, one_mul] using
              (singleton_moment c (fun _ => b) (fun _ => (1 : ℝ)) j)
          · simp [ht, row_single, factor]
        · by_cases ht : k ∈ t <;> simp [hk, ht, row_single, factor, biasValue, moment]
      simpa only [singleton_moment, one_mul, g, mul_comm (gradient c _ j)] using h
    calc
      absSlope (plug a c) b = ∑ i, ∑ j, |gradient a (fun _ => biasValue c b) i| *
          |gradient c (fun _ => b) j| := by
        simp only [absSlope, Fintype.sum_prod_type, chain, abs_mul]
      _ = _ := by simp only [absSlope, Finset.sum_mul, Finset.mul_sum] <;> exact Finset.sum_comm

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) : average (fun x => v (e x)) = average v := by
  dsimp only [average]
  rw [Fintype.card_congr e, e.sum_comp v]

set_option maxHeartbeats 1600000 in
private theorem move_to_fin {α : Type*} [Fintype α] (f : Cube α → ℝ)
    (hf : IsBoolean f) (d : ℕ) (hd : fourierDegree f ≤ d) :
    ∃ g : Cube (Fin (Fintype.card α)) → ℝ, IsBoolean g ∧
      fourierDegree g ≤ d ∧ singletonSum g = singletonSum f := by
  classical
  let e := Fintype.equivFin α
  let E : Cube (Fin (Fintype.card α)) ≃ Cube α :=
    { toFun := fun x i => x (e i)
      invFun := fun x j => x (e.symm j)
      left_inv := fun x => by funext j; simp
      right_inv := fun x => by funext i; simp }
  let g := fun x => f (E x)
  have coeff (s : Finset α) : fourierCoeff g (s.map e.toEmbedding) = fourierCoeff f s := by
    rw [asAvg (inferInstance : Fintype (Cube (Fin (Fintype.card α)))) g (s.map e.toEmbedding),
        asAvg (inferInstance : Fintype (Cube α)) f s]
    simpa [g, E, character] using
      avg_equiv E (fun x => f x * character s x)
  refine ⟨g, fun x => hf (E x), ?_, ?_⟩
  · unfold fourierDegree
    apply Finset.sup_le
    intro s hs
    let t := s.map e.symm.toEmbedding
    have back : t.map e.toEmbedding = s := by
      ext j
      simp [t]
    have hn : fourierCoeff f t ≠ 0 := by
      rw [← coeff t, back]
      exact (Finset.mem_filter.mp hs).2
    have hle : t.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    simpa only [t, Finset.card_map] using hle.trans hd
  · calc
      singletonSum g = ∑ i : α, fourierCoeff g {e i} :=
        (e.sum_comp (fun j => fourierCoeff g {j})).symm
      _ = singletonSum f := by
        unfold singletonSum
        apply Finset.sum_congr rfl
        intro i _
        simpa using coeff {i}

private theorem fair_of_bias (a : Finset ι → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (b : ℝ) (hb : |b| ≤ 1) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ fourierDegree f ≤ d ∧
      (1 - |b|) * absSlope a b ≤ singletonSum f := by
  classical
  let T := 1 - |b|
  let r (i : ι) := if 0 ≤ gradient a (fun _ => b) i then T else -T
  have hT : 0 ≤ T := sub_nonneg.mpr hb
  have hr (i : ι) : |b| + |r i| ≤ 1 := by
    have he : |r i| = T := by
      by_cases hi : 0 ≤ gradient a (fun _ => b) i <;> simp [r, hi, abs_of_nonneg hT]
    rw [he]
    dsimp only [T]
    linarith
  have value : (∑ i, r i * gradient a (fun _ => b) i) = T * absSlope a b := by
    unfold absSlope
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ gradient a (fun _ => b) i
    · simp [r, hi, abs_of_nonneg hi]
    · simp [r, hi, abs_of_neg (lt_of_not_ge hi)]
  obtain ⟨v, hv, dd, hl⟩ := realize_direction a ha d hd (fun _ => b) r hr
  obtain ⟨f, hf, df, sf⟩ := move_to_fin _ hv d dd
  refine ⟨_, f, hf, df, ?_⟩
  rw [sf, ← value]
  exact hl

/-- Pinning only the final leaves pays the loss `1 - |b|` once. -/
theorem fixed_bias_iterates {α : Type} [Fintype α] [DecidableEq α]
    (a : Finset α → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (b : ℝ)
    (hb : |b| ≤ 1) (fixed : biasValue a b = b) :
    ∀ (k : ℕ) (β : Type) [Fintype β] [DecidableEq β] (c : Finset β → ℝ) (e : ℕ),
      IsBoolean (raw c) → (∀ t, c t ≠ 0 → t.card ≤ e) → biasValue c b = b →
      ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ fourierDegree f ≤ d^k * e ∧
        (1 - |b|) * (absSlope a b ^ k * absSlope c b) ≤ singletonSum f := by
  intro k
  induction k with
  | zero =>
    intro β _ _ c e hc he _
    simpa only [pow_zero, one_mul] using fair_of_bias c hc e he b hb
  | succ k ih =>
    intro β _ _ c e hc he hfix
    obtain ⟨h₀,h₁⟩ := jet_plug a c b
    rw [hfix] at h₀ h₁
    have H := ih (α × β) (plug a c) (d*e)
      (raw_plug_boolean a c ha hc) (cap_plug a c d e hd he) (h₀.trans fixed)
    simpa only [pow_succ, h₁, mul_assoc] using H

private theorem sqrt_nat_power (d k : ℕ) :
    Real.sqrt ((d^k : ℕ) : ℝ) = Real.sqrt (d : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem notP_of_fixed_bias {α : Type} [Fintype α] [DecidableEq α]
    (a : Finset α → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (hdpos : 0 < d) (b : ℝ)
    (hb : |b| < 1) (fixed : biasValue a b = b)
    (gain : Real.sqrt (d : ℝ) < absSlope a b) : ¬ P := by
  rintro ⟨C,hC⟩
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hdpos)
  have ht : 0 < 1 - |b| := sub_pos.mpr hb
  have upper (k : ℕ) :
      (1-|b|) * absSlope a b ^ (k+1) ≤ K * Real.sqrt (d : ℝ) ^ (k+1) := by
    obtain ⟨n,f,hf,df,hl⟩ :=
      fixed_bias_iterates a ha d hd b hb.le fixed k α a d ha hd fixed
    have hnat : fourierDegree f ≤ d^(k+1) := by simpa only [pow_succ] using df
    have hreal : (fourierDegree f : ℝ) ≤ ((d^(k+1) : ℕ) : ℝ) := by exact_mod_cast hnat
    calc
      _ ≤ singletonSum f := by simpa only [pow_succ] using hl
      _ ≤ C * Real.sqrt (fourierDegree f) := hC n f hf
      _ ≤ K * Real.sqrt (fourierDegree f) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ K * Real.sqrt ((d^(k+1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal) hK
      _ = _ := by rw [sqrt_nat_power]
  let ρ := absSlope a b / Real.sqrt (d : ℝ)
  have hg : 1 < ρ := (one_lt_div hs).mpr gain
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (K / (1-|b|)) hg
  have H : ρ^(k+1) ≤ K / (1-|b|) := by
    apply (le_div_iff₀ ht).mpr
    dsimp only [ρ]
    rw [div_pow]
    calc
      _ = ((1-|b|) * absSlope a b ^ (k+1)) / Real.sqrt (d : ℝ) ^ (k+1) := by ring
      _ ≤ K := (div_le_iff₀ (pow_pos hs _)).mpr (upper k)
  have hinc : ρ^k ≤ ρ^(k+1) := by
    calc
      ρ^k = ρ^k * 1 := (mul_one _).symm
      _ ≤ ρ^k * ρ := mul_le_mul_of_nonneg_left hg.le (pow_nonneg (le_trans zero_le_one hg.le) k)
      _ = _ := (pow_succ ρ k).symm
  exact (not_lt_of_ge (hinc.trans H)) hk

def intFactor (s t : Finset ι) (i : ι) (p q : ℤ) : ℤ :=
  if i ∈ s then (if i ∈ t then q else 0) else (if i ∈ t then p else q)

def intMoment (z : Finset ι → ℤ) (p q : ℤ) (s : Finset ι) : ℤ :=
  ∑ t, z t * ∏ i, intFactor s t i p q

private theorem rational_moment (z : Finset ι → ℤ) (M p q : ℤ)
    (hq : 0 < q) (s : Finset ι) :
    moment (fun t => (z t : ℝ) / M) (fun _ => (p : ℝ) / q) (fun _ => 1) s =
      (intMoment z p q s : ℝ) / ((M * q ^ Fintype.card ι : ℤ) : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have localFactor (t : Finset ι) (i : ι) :
      factor s t i ((p : ℝ) / q) 1 = (intFactor s t i p q : ℝ) / q := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [factor, intFactor, hs, ht, hq']
  simp only [moment, intMoment, localFactor, Int.cast_sum, Int.cast_mul, Int.cast_prod,
    Int.cast_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.sum_div, div_mul_div_comm]

/-- Every hypothesis on the proposed gate is a finite integer test. `p/q` is
the sign mean, not the probability of `true`. The singleton test takes
absolute values before summing, so opposing partial derivatives do not cancel. -/
theorem notP_of_integer_gate {α : Type} [Fintype α] [DecidableEq α]
    (z : Finset α → ℤ) (M p q : ℤ) (d : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hp : |p| < q) (hd : 0 < d)
    (bits : ∀ x : Cube α, QuarticSV.synth z x = -M ∨ QuarticSV.synth z x = M)
    (cap : ∀ t, z t ≠ 0 → t.card ≤ d)
    (fixed : intMoment z p q ∅ * q = p * (M * q ^ Fintype.card α))
    (gain : (d : ℤ) * (M * q ^ Fintype.card α)^2 <
      (∑ i : α, |intMoment z p q {i}|)^2) : ¬ P := by
  classical
  let a (t : Finset α) : ℝ := (z t : ℝ) / M
  let b : ℝ := (p : ℝ) / q
  let D : ℤ := M * q ^ Fintype.card α
  let A : ℤ := ∑ i : α, |intMoment z p q {i}|
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hDr : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from mul_pos hM (pow_pos hq _))
  have ha : IsBoolean (raw a) := by
    intro x
    have wal (t : Finset α) :
        atom t (fun _ => 0) (fun _ => 1) x = (QuarticSV.wal t x : ℝ) := by
      rw [atom, QuarticSV.wal, Int.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ t <;> cases hx : x i <;>
        norm_num [QuarticSV.bitWeight, hi, hx, sign]
    have val : raw a x = (QuarticSV.synth z x : ℝ) / M := by
      simp only [raw, table, a, wal, QuarticSV.synth, Int.cast_sum, Int.cast_mul,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [val]
    rcases bits x with h | h
    · left
      simp [h, hMr.ne']
    · right
      simp [h, hMr.ne']
  have hm (s : Finset α) :
      moment a (fun _ => b) (fun _ => 1) s = (intMoment z p q s : ℝ) / D :=
    rational_moment z M p q hq s
  apply notP_of_fixed_bias a ha d (fun t ht => cap t (fun hz => ht (by simp [a, hz]))) hd b
  · dsimp only [b]
    rw [abs_div, abs_of_pos hqr]
    apply (div_lt_iff₀ hqr).mpr
    rw [one_mul]
    exact_mod_cast hp
  · rw [biasValue, hm]
    apply (div_eq_div_iff hDr.ne' hqr.ne').mpr
    exact_mod_cast fixed
  · have hg (i : α) :
        gradient a (fun _ => b) i = (intMoment z p q {i} : ℝ) / D := by
      simpa only [singleton_moment, one_mul] using hm {i}
    have slope : absSlope a b = (A : ℝ) / D := by
      simp only [absSlope, hg, abs_div, abs_of_pos hDr, A,
        Int.cast_sum, Int.cast_abs, Finset.sum_div]
    have hA : 0 ≤ (A : ℝ) := by
      exact_mod_cast (show 0 ≤ A from Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hgain : (d : ℝ) * (D : ℝ)^2 < (A : ℝ)^2 := by
      exact_mod_cast gain
    rw [slope]
    apply (lt_div_iff₀ hDr).mpr
    by_contra! h
    have hh := pow_le_pow_left₀ hA h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
    exact (not_le_of_gt hgain) hh

end BiasPin



end Problem
