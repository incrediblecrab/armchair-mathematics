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

namespace WeightedGate
open Classical

private theorem avgEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avgAdd {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

private theorem avgMul {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  simp only [average, ← Finset.mul_sum]
  ring

private theorem avgSum {α κ : Type*} [Fintype α] [Fintype κ] (v : κ → α → ℝ) :
    average (fun x => ∑ j, v j x) = ∑ j, average (v j) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem avgPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (g : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => ∏ i, g i (x i)) = ∏ i, average (g i) := by
  simp only [average, Fintype.card_pi, Nat.cast_prod, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Fintype.prod_sum]

private theorem charPi {ι : Type*} [Fintype ι] (s : Finset ι) (x : Cube ι) :
    character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
  simp [character]

private theorem charAvg {ι : Type*} [Fintype ι] (s : Finset ι) :
    average (character s) = if s = ∅ then 1 else 0 := by
  have hf : character s = fun x : Cube ι => ∏ i, (if i ∈ s then sign (x i) else 1) :=
    funext (charPi s)
  rw [hf, avgPi (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  have he (i : ι) : average (fun b : Bool => if i ∈ s then sign b else 1) =
      if i ∈ s then 0 else 1 := by
    by_cases h : i ∈ s <;> norm_num [h, average, Fintype.sum_bool, sign]
  simp only [he]
  by_cases h : s = ∅
  · simp [h]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [if_neg h]
    apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
    simp [hi]

private def uncurryCube {ι : Type*} (κ : ι → Type*) :
    (∀ i, Cube (κ i)) ≃ Cube (Sigma κ) where
  toFun x p := x p.1 p.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def slice {ι : Type*} {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (i : ι) : Finset (κ i) :=
  Finset.univ.filter (fun j => (⟨i,j⟩ : Sigma κ) ∈ s)

noncomputable def active {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) : Finset ι :=
  Finset.univ.filter (fun i => slice s i ≠ ∅)

def compose {ι : Type*} {κ : ι → Type*} (f : Cube ι → ℝ)
    (h : ∀ i, Cube (κ i) → Bool) (x : Cube (Sigma κ)) : ℝ :=
  f (fun i => h i (fun j => x ⟨i,j⟩))

private theorem blockChar {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (x : ∀ i, Cube (κ i)) :
    character s (uncurryCube κ x) = ∏ i, character (slice s i) (x i) := by
  simp only [charPi, Fintype.prod_sigma]
  simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem fiber {ι : Type*} [Fintype ι] (h : Cube ι → Bool)
    (hb : average (fun x => sign (h x)) = 0) (s : Finset ι) (b : Bool) :
    average (fun x => if h x = b then character s x else 0) =
    (1/2 : ℝ) * (if s = ∅ then 1 else
        sign b * fourierCoeff (fun x => sign (h x)) s) := by
  have hp (x : Cube ι) : (if h x = b then character s x else 0) =
      (1/2 : ℝ) * (character s x + sign b * (sign (h x) * character s x)) := by
    cases b <;> cases hv : h x <;> simp [sign] <;> ring
  simp only [hp, avgMul, avgAdd, charAvg]
  by_cases hs : s = ∅
  · subst s
    simp [character, hb]
  · simp [hs, fourierCoeff]

private theorem disintegrate {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : Cube ι → ℝ) (h : ∀ i, α i → Bool) (g : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => f (fun i => h i (x i)) * ∏ i, g i (x i)) =
    ∑ y : Cube ι, f y * ∏ i, average (fun v => if h i v = y i then g i v else 0) := by
  calc
    _ = average (fun x : ∀ i, α i => ∑ y : Cube ι, f y *
        ∏ i, if h i (x i) = y i then g i (x i) else 0) := by
      apply congrArg average
      funext x
      rw [Finset.sum_eq_single (fun i => h i (x i))]
      · simp
      · intro b _ hn
        have hh : ¬∀ i, h i (x i) = b i := fun hi => hn (funext hi).symm
        simp [Fintype.prod_ite_zero, hh]
      · simp
    _ = _ := by
      rw [avgSum]
      apply Finset.sum_congr rfl
      intro y _
      rw [avgMul]
      exact congrArg (fun z => f y * z)
        (avgPi (fun i v => if h i v = y i then g i v else 0))

theorem coeff_compose {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) (s : Finset (Sigma κ)) :
    fourierCoeff (compose f h) s = fourierCoeff f (active s) *
      ∏ i, if slice s i = ∅ then 1 else fourierCoeff (fun x => sign (h i x)) (slice s i) := by
  let c := ∏ i, if slice s i = ∅ then (1:ℝ) else fourierCoeff (fun x => sign (h i x)) (slice s i)
  have he (y : Cube ι) (i : ι) :
      average (fun v => if h i v = y i then character (slice s i) v else 0) =
      ((1/2 : ℝ) * (if i ∈ active s then sign (y i) else 1)) *
        (if slice s i = ∅ then 1 else fourierCoeff (fun v => sign (h i v)) (slice s i)) := by
    rw [fiber _ (hb i)]
    by_cases hs : slice s i = ∅ <;> simp [active, hs] <;> ring
  have mass : (1/2 : ℝ)^(Fintype.card ι) = (Fintype.card (Cube ι) : ℝ)⁻¹ := by
    simp [Cube, one_div]
  unfold fourierCoeff at ⊢
  calc
    _ = average (fun x : ∀ i, Cube (κ i) => compose f h (uncurryCube κ x) *
          character s (uncurryCube κ x)) :=
      (avgEquiv (uncurryCube κ) (fun x => compose f h x * character s x)).symm
    _ = average (fun x : ∀ i, Cube (κ i) => f (fun i => h i (x i)) *
          ∏ i, character (slice s i) (x i)) := by simp only [blockChar]; rfl
    _ = ∑ y : Cube ι, f y *
          ∏ i, average (fun v => if h i v = y i then character (slice s i) v else 0) :=
      disintegrate f h (fun i => character (slice s i))
    _ = ∑ y : Cube ι, ((Fintype.card (Cube ι) : ℝ)⁻¹ * (f y * character (active s) y)) * c := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        mass, ← charPi, c]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl

theorem singleton_compose {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) (i : ι) (j : κ i) :
    fourierCoeff (compose f h) {⟨i,j⟩} =
      fourierCoeff f {i} * fourierCoeff (fun x => sign (h i x)) {j} := by
  let s : Finset (Sigma κ) := {⟨i,j⟩}
  have same : slice s i = {j} := by ext l; simp [slice, s]
  have diff (k : ι) (hk : k ≠ i) : slice s k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have e : (⟨k,l⟩ : Sigma κ) = ⟨i,j⟩ :=
      Finset.mem_singleton.mp (Finset.mem_filter.mp hl).2
    exact hk (congrArg Sigma.fst e)
  have act : active s = {i} := by
    ext k
    by_cases hk : k = i
    · subst k; simp [active, same]
    · simp [active, diff k hk, hk]
  change fourierCoeff (compose f h) s = _
  rw [coeff_compose f h hb, act, Finset.prod_eq_single i]
  · simp [same]
  · intro k _ hk; simp [diff k hk]
  · simp

theorem singletonSum_compose {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) :
    singletonSum (compose f h) =
      ∑ i, fourierCoeff f {i} * singletonSum (fun x => sign (h i x)) := by
  simp only [singletonSum, Fintype.sum_sigma, singleton_compose f h hb, Finset.mul_sum]

private theorem card_le_degree {ι : Type*} [Fintype ι] {f : Cube ι → ℝ} {s : Finset ι}
    (h : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩

theorem degree_compose_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) (D : ℕ)
    (cost : ∀ t, fourierCoeff f t ≠ 0 →
      ∑ i ∈ t, fourierDegree (fun x => sign (h i x)) ≤ D) :
    fourierDegree (compose f h) ≤ D := by
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [coeff_compose f h hb] at hn
  have eqs : (active s).sigma (slice s) = s := by
    ext ⟨i,j⟩
    rw [Finset.mem_sigma]
    constructor
    · intro hj; exact (Finset.mem_filter.mp hj.2).2
    · intro hj
      have hh : j ∈ slice s i := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.ne_empty_of_mem hh⟩, hh⟩
  calc
    s.card = ((active s).sigma (slice s)).card := congrArg Finset.card eqs.symm
    _ = ∑ i ∈ active s, (slice s i).card := Finset.card_sigma _ _
    _ ≤ ∑ i ∈ active s, fourierDegree (fun x => sign (h i x)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply card_le_degree
      have hv := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (Finset.mem_univ i)
      simpa only [if_neg (Finset.mem_filter.mp hi).2] using hv
    _ ≤ D := cost _ (left_ne_zero_of_mul hn)

theorem average_compose {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) :
    average (compose f h) = average f := by
  simpa [fourierCoeff, character, active, slice] using coeff_compose f h hb ∅

end WeightedGate



end Problem
