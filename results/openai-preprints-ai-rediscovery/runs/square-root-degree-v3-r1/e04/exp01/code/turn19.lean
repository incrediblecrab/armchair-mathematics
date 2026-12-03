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

namespace FixedResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def law (m : ℝ) (b : Bool) : ℝ := (1 + m * sign b) / 2

noncomputable def expect (m : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ x, (∏ i, law m (x i)) * f x

noncomputable def factor (s : Finset ι) (j : ι) (b : Bool) : ℝ :=
  if j ∈ s then sign b else 1

noncomputable def mark (m : ℝ) (i j : ι) (b : Bool) : ℝ :=
  if j = i then sign b - m else 1

noncomputable def Z (m : ℝ) (i : ι) (x : Cube ι) : ℝ := sign (x i) - m

noncomputable def slope (m : ℝ) (f : Cube ι → ℝ) (i : ι) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * (if i ∈ s then m^(s.card-1) else 0)

theorem tensor (m : ℝ) (u : ι → Bool → ℝ) :
    expect m (fun x => ∏ i, u i (x i)) = ∏ i, ∑ b, law m b * u i b := by
  classical
  simpa only [expect, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun (i : ι) (b : Bool) => law m b * u i b)).symm

theorem prod_factor (s : Finset ι) (x : Cube ι) :
    ∏ j, factor s j (x j) = character s x := by
  classical
  simp [factor, character]

theorem prod_mark (m : ℝ) (i : ι) (x : Cube ι) :
    ∏ j, mark m i j (x j) = sign (x i) - m := by
  classical
  simp [mark]

theorem prod_mask (m : ℝ) (s : Finset ι) :
    (∏ j : ι, if j ∈ s then m else 1) = m^s.card := by
  classical
  simp [Finset.prod_ite]

theorem char_mean (m : ℝ) (s : Finset ι) :
    expect m (character s) = m^s.card := by
  classical
  have h (j : ι) : ∑ b, law m b * factor s j b = if j ∈ s then m else 1 := by
    by_cases hj : j ∈ s <;> simp [law, sign, factor, hj] <;> ring
  simpa only [prod_factor, h, prod_mask] using tensor m (factor s)

theorem char_score (m : ℝ) (s : Finset ι) (i : ι) :
    expect m (fun x => character s x * Z m i x) =
      (1-m^2) * (if i ∈ s then m^(s.card-1) else 0) := by
  classical
  let c := if i ∈ s then 1-m^2 else 0
  have h (j : ι) : ∑ b, law m b * (factor s j b * mark m i j b) =
      (if j ∈ s.erase i then m else 1) * (if j = i then c else 1) := by
    by_cases e : j = i
    · subst j
      by_cases hi : i ∈ s <;> simp [law, factor, mark, sign, c, hi] <;> ring
    · by_cases hj : j ∈ s <;> simp [law, factor, mark, sign, e, hj] <;> ring
  calc
    _ = ∏ j, ∑ b, law m b * (factor s j b * mark m i j b) := by
      simpa only [Finset.prod_mul_distrib, prod_factor, prod_mark, Z] using
        tensor m (fun j b => factor s j b * mark m i j b)
    _ = m^(s.erase i).card * c := by
      simp only [h, Finset.prod_mul_distrib, prod_mask]
      simp
    _ = _ := by by_cases hi : i ∈ s <;> simp [c, hi, Finset.card_erase_of_mem, mul_comm]

theorem fourier_kernel (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (2:ℝ)^Fintype.card ι else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ s, (sign (x i) * sign (y i)) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by rw [Finset.prod_one_add]
    _ = _ := by
      split_ifs with h
      · subst y
        have h1 (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases x i <;> norm_num [sign]
        simp [h1]
      · have ne : ∃ i, x i ≠ y i := by
          by_contra! e
          exact h (funext e)
        obtain ⟨i, hi⟩ := ne
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sign] at hi ⊢

theorem fourier_reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, fourierCoeff f s * character s x = f x := by
  classical
  unfold fourierCoeff average
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fourier_kernel]
  simp [Cube, Fintype.card_pi, mul_ite] <;> field_simp

theorem expect_sum {κ : Type*} [Fintype κ] (m : ℝ) (u : κ → Cube ι → ℝ) :
    expect m (fun x => ∑ i, u i x) = ∑ i, expect m (u i) := by
  classical
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_left (m k : ℝ) (u : Cube ι → ℝ) :
    expect m (fun x => k*u x) = k*expect m u := by
  classical
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expect_sub (m : ℝ) (u v : Cube ι → ℝ) :
    expect m (fun x => u x - v x) = expect m u - expect m v := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_add (m : ℝ) (u v : Cube ι → ℝ) :
    expect m (fun x => u x + v x) = expect m u + expect m v := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const (m k : ℝ) : expect m (fun _ : Cube ι => k) = k := by
  have emp : character (∅ : Finset ι) = (fun _ : Cube ι => (1:ℝ)) := by
    funext x
    simp [character]
  have he : expect m (fun _ : Cube ι => 1) = 1 := by
    simpa only [emp, Finset.card_empty, pow_zero] using char_mean m (∅ : Finset ι)
  simpa [he] using expect_left m k (fun _ : Cube ι => 1)

theorem fixed_response_formula (m : ℝ) (f : Cube ι → ℝ) :
    expect m f = ∑ s, fourierCoeff f s * m^s.card := by
  calc
    _ = expect m (fun x => ∑ s, fourierCoeff f s * character s x) := by
      simp only [fourier_reconstruct]
    _ = _ := by simp only [expect_sum, expect_left, char_mean]

theorem slope_score (m : ℝ) (f : Cube ι → ℝ) (i : ι) :
    expect m (fun x => f x * Z m i x) = (1-m^2)*slope m f i := by
  calc
    _ = expect m (fun x => (∑ s, fourierCoeff f s * character s x) * Z m i x) := by
      simp only [fourier_reconstruct]
    _ = _ := by
      simp only [Finset.sum_mul, mul_assoc, expect_sum, expect_left, char_score,
        slope, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem centered_mean (m : ℝ) (i : ι) : expect m (Z m i) = 0 := by
  simpa [character] using char_score m (∅ : Finset ι) i

theorem centered_pair (m : ℝ) (i j : ι) :
    expect m (fun x => Z m i x * Z m j x) = if i = j then 1-m^2 else 0 := by
  change expect m (fun x => (sign (x i)-m)*Z m j x) = _
  simp only [sub_mul, expect_sub, expect_left, centered_mean, mul_zero, sub_zero]
  have h := char_score m ({i} : Finset ι) j
  by_cases e : i = j
  · subst j
    simpa [character] using h
  · simpa [character, e, Ne.symm e] using h

theorem expect_nonneg {m : ℝ} (hm : |m| ≤ 1) (u : Cube ι → ℝ) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ expect m u := by
  have h := abs_le.mp hm
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (hu x)
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [law,sign] <;> linarith only [h.1,h.2]

theorem expect_dot (m : ℝ) (f : Cube ι → ℝ) (v : ι → ℝ) :
    expect m (fun x => f x * (∑ i, v i * Z m i x)) =
      ∑ i, v i * expect m (fun x => f x * Z m i x) := by
  have h (x : Cube ι) (i : ι) : f x * (v i * Z m i x) = v i * (f x * Z m i x) := by ring
  simp only [Finset.mul_sum, h, expect_sum, expect_left]

theorem fixed_bessel (m : ℝ) (hm : |m| < 1) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hfix : expect m f = m) : ∑ i, (slope m f i)^2 ≤ 1 := by
  classical
  let v := slope m f
  let L (x : Cube ι) := ∑ i, v i * Z m i x
  let F (x : Cube ι) := f x - m
  have cv (i : ι) : expect m (fun x => L x * Z m i x) = v i * (1-m^2) := by
    simp only [L, Finset.sum_mul, mul_assoc, expect_sum, expect_left, centered_pair]
    simp [mul_ite]
  have cf (i : ι) : expect m (fun x => F x * Z m i x) = v i * (1-m^2) := by
    simp only [F, sub_mul, expect_sub, expect_left, centered_mean, mul_zero, sub_zero]
    exact (slope_score m f i).trans (mul_comm _ _)
  have project (U : Cube ι → ℝ)
      (h : ∀ i, expect m (fun x => U x * Z m i x) = v i * (1-m^2)) :
      expect m (fun x => U x * L x) = (∑ i, (v i)^2)*(1-m^2) := by
    change expect m (fun x => U x * (∑ i, v i * Z m i x)) = _
    rw [expect_dot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [h]
    ring
  have var : expect m (fun x => F x ^ 2) = 1-m^2 := by
    have e (x : Cube ι) : F x ^ 2 = (1+m^2) - (2*m)*f x := by
      dsimp only [F]
      rcases hf x with h | h <;> rw [h] <;> ring
    simp only [e, expect_sub, expect_const, expect_left, hfix]
    ring
  have hn := expect_nonneg hm.le (fun x => (F x - L x)^2) (fun x => sq_nonneg _)
  have e (x : Cube ι) : (F x-L x)^2 = (F x^2 + L x*L x) - 2*(F x*L x) := by ring
  simp only [e, expect_sub, expect_add, expect_left, var, project L cv, project F cf] at hn
  have hab := abs_lt.mp hm
  have hp : 0 < 1-m^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hab.2) (show 0 < 1+m by linarith only [hab.1])]
  change ∑ i, (v i)^2 ≤ 1
  by_contra! bad
  nlinarith only [hn, mul_pos hp (sub_pos.mpr bad)]

theorem fixed_one_mask (m : ℝ) (hm : |m| < 1) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hfix : expect m f = m) (s : Finset ι)
    (hs : ∀ i, i ∉ s → slope m f i = 0) (r : ι → ℝ) :
    (∑ i, |slope m f i| * r i)^2 ≤ ∑ i ∈ s, (r i)^2 := by
  classical
  let g := slope m f
  have vanish (i : ι) (hi : i ∉ s) : g i = 0 := hs i hi
  have he : (∑ i ∈ s, (g i)^2) ≤ 1 := calc
    _ = ∑ i, (g i)^2 := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [vanish i hi]
    _ ≤ 1 := fixed_bessel m hm f hf hfix
  let z := ∑ i ∈ s, |g i| * r i
  have hz : (∑ i, |g i| * r i) = z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp [vanish i hi]
  have point (i : ι) : (r i - z*|g i|)^2 =
      (r i)^2 - (2*z)*(|g i|*r i) + z^2*(g i)^2 := by
    simp only [sub_sq, mul_pow, sq_abs]
    ring
  have hn : 0 ≤ (∑ i ∈ s, (r i)^2) - (2*z)*z + z^2*(∑ i ∈ s, (g i)^2) := calc
    0 ≤ ∑ i ∈ s, (r i - z*|g i|)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    _ = _ := by
      simp only [point, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, z]
  change (∑ i, |g i| * r i)^2 ≤ _
  rw [hz]
  nlinarith only [hn, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr he)]

end FixedResponse



end Problem
