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

namespace Biased14

open QuarticSV Polynomial

abbrev ZP := Polynomial ℤ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wt (x : Cube ι) : ZP :=
  ∏ i, if x i then X else 1

theorem wt_nonneg (x : Cube ι) (k : ℕ) : 0 ≤ (wt x).coeff k := by
  classical
  simp [wt, Finset.prod_ite, coeff_X_pow] <;> split <;> decide

theorem wal_gen (s : Finset ι) :
    ∑ x : Cube ι, C (wal s x) * wt x =
      (1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card) := by
  classical
  have one (i : ι) : (∑ b : Bool, (C (bitWeight s i b) : ZP) *
      (if b then X else 1)) = if i ∈ s then 1-X else 1+X := by
    by_cases h : i ∈ s <;> simp [h, bitWeight] <;> ring
  have hc : (Finset.univ.filter (fun i : ι => i ∉ s)).card =
      Fintype.card ι - s.card := by
    rw [← Finset.card_compl]
    congr 1
    ext i
    simp
  calc
    _ = ∑ x : Cube ι, ∏ i, ((C (bitWeight s i (x i)) : ZP) *
          (if x i then X else 1)) := by
      simp only [wal, wt, map_prod, Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ b : Bool, ((C (bitWeight s i b) : ZP) *
          (if b then X else 1)) := by rw [Fintype.prod_sum]
    _ = _ := by
      simp only [one, Finset.prod_ite]
      simp [hc]

theorem synth_gen (a : Finset ι → ℤ) :
    ∑ x : Cube ι, C (synth a x) * wt x =
      ∑ s, C (a s) * ((1-X : ZP)^s.card * (1+X : ZP)^(Fintype.card ι-s.card)) := by
  classical
  simp only [synth, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wal_gen]

def row : ℕ → ℕ → ℕ → ℤ
  | 0, n, k => n.choose k
  | m+1, n, 0 => row m n 0
  | m+1, n, k+1 => row m n (k+1) - row m n k

theorem row_zero (n k : ℕ) :
    ((1+X : ZP)^n).coeff k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    cases k <;> simp [ih, Nat.choose_succ_succ, add_comm]

theorem row_eq (m n k : ℕ) :
    ((1-X : ZP)^m * (1+X : ZP)^n).coeff k = row m n k := by
  induction m generalizing k with
  | zero => simp [row, row_zero]
  | succ m ih =>
    rw [pow_succ, mul_right_comm _ (1-X), mul_sub, mul_one]
    cases k <;> simp [ih, row]

def level (a : Finset ι → ℤ) (k : ℕ) : ℤ :=
  ∑ s, if s.card = k then a s else 0

theorem repack (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (w : ℕ → ℤ) : ∑ s, a s * w s.card = ∑ k ∈ Finset.range 5, level a k * w k := by
  classical
  simp only [level, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card < 5
  · simp [ite_mul, h]
  · have hs : a s = 0 := hd s (by omega)
    simp [hs]

theorem layer_cap (a : Finset ι → ℤ) (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (hb : ∀ x, synth a x = -8 ∨ synth a x = 8) (k : ℕ) :
    let n := Fintype.card ι;
    let v := ∑ d ∈ Finset.range 5, level a d * row d (n-d) k;
    -(8 * (n.choose k : ℤ)) ≤ v ∧ v ≤ 8 * (n.choose k : ℤ) := by
  classical
  dsimp only
  have h := congrArg (fun p : ZP => p.coeff k) (synth_gen a)
  simp only [finsetSum_coeff, coeff_C_mul, row_eq] at h
  rw [repack a hd (fun d => row d (Fintype.card ι-d) k)] at h
  have he := congrArg (fun p : ZP => p.coeff k) (wal_gen (∅ : Finset ι))
  simp [wal, bitWeight, row_zero] at he
  rw [← h, ← he]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro x hx <;>
    rcases hb x with h' | h' <;> rw [h'] <;> nlinarith [wt_nonneg x k]

def polarity (d : ℕ) : ℤ := if d = 2 ∨ d = 3 then -1 else 1

theorem rejection (a : Finset ι → ℤ) (hn : Fintype.card ι = 14)
    (hd : ∀ s : Finset ι, 4 < s.card → a s = 0)
    (h0 : level a 0 = 4) (h1 : level a 1 = 14) :
    ¬ (∀ x, synth a x = -8 ∨ synth a x = 8) := by
  intro hb
  have cost := ((eight_iff a).mp hb).2
  have pointwise (s : Finset ι) : a s * polarity s.card ≤ a s ^ 2 := by
    by_cases h : a s = 0
    · simp [h]
    · rcases lt_or_gt_of_ne h with hh | hh <;> unfold polarity <;> split <;>
        nlinarith [Int.le_sub_one_of_lt hh, sq_nonneg (a s)]
  have sumcost := le_trans (Finset.sum_le_sum (fun s _ => pointwise s)) cost
  rw [repack a hd polarity] at sumcost
  have b0 := (layer_cap a hd hb 0).2
  have b14 := (layer_cap a hd hb 14).2
  have b5 := (layer_cap a hd hb 5).2
  have b12 := (layer_cap a hd hb 12).1
  norm_num [hn, Finset.sum_range_succ, h0, h1, polarity, row, Nat.choose]
    at b0 b14 b5 b12 sumcost
  linarith only [b0, b14, b5, b12, sumcost]

theorem level_one (a : Finset ι → ℤ) : level a 1 = ∑ i : ι, a {i} := by
  classical
  unfold level
  calc
    _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then a s else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : s.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
        simp
      · have ne (i : ι) : s ≠ {i} := fun he => h (by simp [he])
        simp [h, ne]
    _ = _ := by rw [Finset.sum_comm]; simp

end Biased14

namespace QuarticBridge

open QuarticSV
noncomputable section
variable {ι : Type*} [Fintype ι]

section
open scoped Classical

theorem kernel (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s : Finset ι, ∏ i ∈ s, sign (x i) * sign (y i) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add]
      simp
    _ = _ := by
      split_ifs with h
      · subst y
        have hc (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases x i <;> norm_num [sign]
        simp [hc, Cube, Fintype.card_pi]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! H
          exact h (funext H)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem reconstruction (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, fourierCoeff f s * character s x = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
      simp only [fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      all_goals congr! 12 <;> first | exact Subsingleton.elim _ _ | rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite, hc, mul_left_comm]

end

variable [DecidableEq ι]

theorem wal_cast (s : Finset ι) (x : Cube ι) :
    (wal s x : ℝ) = character s x := by
  classical
  have one (i : ι) : (bitWeight s i (x i) : ℝ) =
      if i ∈ s then sign (x i) else 1 := by
    by_cases h : i ∈ s <;> cases e : x i <;> simp [bitWeight, sign, e, h]
  simp [wal, character, one]

def upper (b : Finset ι → ℝ) (t : Finset ι) : ℝ :=
  ∑ s, if t ⊆ s then b s else 0

theorem samples (f : Cube ι → ℝ) (u : Finset ι) :
    f (point u) = ∑ t ∈ u.powerset, (-2 : ℝ)^t.card * upper (fourierCoeff f) t := by
  classical
  have pt (s : Finset ι) : character s (point u) =
      ∑ t ∈ u.powerset, if t ⊆ s then (-2 : ℝ)^t.card else 0 := by
    rw [← wal_cast, wal_point, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t ⊆ s <;> simp [h]
  calc
    _ = ∑ s, fourierCoeff f s * character s (point u) := (reconstruction _ _).symm
    _ = _ := by
      simp only [pt, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [upper, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : t ⊆ s <;> simp [h, mul_comm]

def ints : Subring ℝ := (Int.castRingHom ℝ).range

theorem of_powerset (w : Finset ι → ℝ)
    (H : ∀ u : Finset ι, (∑ t ∈ u.powerset, w t) ∈ ints) (u : Finset ι) :
    w u ∈ ints := by
  classical
  induction u using Finset.strongInductionOn
  rename_i u ih
  have hu : u ∈ u.powerset := Finset.mem_powerset.mpr (by rfl)
  have he : (∑ t ∈ u.powerset.erase u, w t) ∈ ints := by
    apply ints.sum_mem
    intro t ht
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp hsub) hne)
  have hs := H u
  rw [← Finset.sum_erase_add u.powerset w hu] at hs
  simpa using ints.sub_mem hs he

theorem of_upper (b : Finset ι → ℝ) (hu : ∀ t, 8 * upper b t ∈ ints)
    (s : Finset ι) : 8 * b s ∈ ints := by
  classical
  suffices aux : ∀ (k : ℕ) (t : Finset ι), Fintype.card ι - t.card = k →
      8 * b t ∈ ints from aux _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t hk
    have ht := hu t
    unfold upper at ht
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ t)] at ht
    have he : (∑ s ∈ Finset.univ.erase t, 8 * (if t ⊆ s then b s else 0)) ∈ ints := by
      apply ints.sum_mem
      intro s hs
      by_cases h : t ⊆ s
      · rw [if_pos h]
        have ltcard : t.card < s.card := Finset.card_lt_card
          (lt_of_le_of_ne h (Ne.symm (Finset.mem_erase.mp hs).1))
        have bound := Finset.card_le_univ s
        exact ih (Fintype.card ι - s.card) (by omega) s rfl
      · simpa [h] using ints.zero_mem
    simpa using ints.sub_mem ht he

theorem granularity (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 4)
    (s : Finset ι) : 8 * fourierCoeff f s ∈ ints := by
  classical
  have cut (t : Finset ι) (ht : 4 < t.card) : fourierCoeff f t = 0 := by
    by_contra hn
    have h : t.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hn⟩)
    omega
  let w (t : Finset ι) : ℝ :=
    ((-2 : ℝ)^t.card * upper (fourierCoeff f) t - (if t = ∅ then 1 else 0)) / 2
  have hw (u : Finset ι) : w u ∈ ints := by
    apply of_powerset
    intro v
    have hsum : (∑ t ∈ v.powerset, w t) = (f (point v) - 1) / 2 := by
      simp [w, ← Finset.sum_div, Finset.sum_sub_distrib, ← samples]
    rw [hsum]
    rcases hb (point v) with h | h <;> rw [h]
    · refine ⟨-1, ?_⟩
      norm_num
    · simpa using ints.zero_mem
  apply of_upper
  intro t
  by_cases big : 4 < t.card
  · have hu : upper (fourierCoeff f) t = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      by_cases h : t ⊆ r
      · simp [h, cut r (lt_of_lt_of_le big (Finset.card_le_card h))]
      · simp [h]
    simpa [hu] using ints.zero_mem
  · obtain ⟨z, hz⟩ := hw t
    change (z : ℝ) = w t at hz
    dsimp only [w] at hz
    by_cases ht : t = ∅
    · subst t
      refine ⟨16*z+8, ?_⟩
      change ((16*z+8 : ℤ) : ℝ) = _
      norm_num at hz
      push_cast
      linarith
    · rw [if_neg ht, sub_zero] at hz
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      have small : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
      rcases small with h | h | h | h <;> norm_num [h] at hz
      · refine ⟨-8*z, ?_⟩
        change ((-8*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨4*z, ?_⟩
        change ((4*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨-2*z, ?_⟩
        change ((-2*z : ℤ) : ℝ) = _
        push_cast
        linarith
      · refine ⟨z, ?_⟩
        change (z : ℝ) = _
        linarith

theorem model (f : Cube ι → ℝ) (hb : IsBoolean f) (hd : fourierDegree f ≤ 4) :
    ∃ a : Finset ι → ℤ, (∀ s, (a s : ℝ) = 8 * fourierCoeff f s) ∧
      (∀ s, 4 < s.card → a s = 0) ∧ (∀ x, synth a x = -8 ∨ synth a x = 8) := by
  classical
  have hex (s : Finset ι) : ∃ z : ℤ, (z : ℝ) = 8 * fourierCoeff f s :=
    granularity f hb hd s
  choose a ha using hex
  refine ⟨a, ha, ?_, ?_⟩
  · intro s hs
    by_contra hn
    have hc : fourierCoeff f s ≠ 0 := by
      intro h
      have hz := ha s
      simp [h] at hz
      exact hn hz
    have h : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc⟩)
    omega
  · intro x
    have he : (synth a x : ℝ) = 8 * f x := by
      simp only [synth, Int.cast_sum, Int.cast_mul, ha, wal_cast, mul_assoc,
        ← Finset.mul_sum, reconstruction]
    rcases hb x with h | h
    · left
      rw [h] at he
      norm_num at he
      exact_mod_cast he
    · right
      rw [h] at he
      norm_num at he
      exact_mod_cast he

theorem no_biased14 (f : Cube ι → ℝ) (hn : Fintype.card ι = 14)
    (hb : IsBoolean f) (hd : fourierDegree f ≤ 4)
    (hm : fourierCoeff f ∅ = 1 / 2) (hL : singletonSum f = 7 / 4) : False := by
  classical
  obtain ⟨a, ha, hdeg, hbool⟩ := model f hb hd
  have hz := ha ∅
  rw [hm] at hz
  norm_num at hz
  have hzero : a ∅ = 4 := by exact_mod_cast hz
  have h0 : Biased14.level a 0 = 4 := by
    simpa [Biased14.level, Finset.card_eq_zero] using hzero
  have he : ((∑ i : ι, a {i} : ℤ) : ℝ) = 8 * singletonSum f := by
    simp only [singletonSum, Int.cast_sum, ha, Finset.mul_sum]
  rw [hL] at he
  norm_num at he
  have h1 : Biased14.level a 1 = 14 := by
    rw [Biased14.level_one]
    exact_mod_cast he
  exact Biased14.rejection a hn hdeg h0 h1 hbool

end
end QuarticBridge



end Problem
