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

namespace CutTree

open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def Ag (s : Finset ι) (x y : Cube ι) : Prop := ∀ i ∈ s, x i = y i

def Loc (f : Cube ι → ℝ) (s a : Finset ι) (x : Cube ι) : Prop :=
  ∀ y z, Ag s x y → Ag s x z → Ag a y z → f y = f z

def mix (a : Finset ι) (u v : Cube ι) : Cube ι := fun i => if i ∈ a then u i else v i

theorem ag_mono {s t : Finset ι} {x y : Cube ι} (h : s ⊆ t) (k : Ag t x y) :
    Ag s x y := fun i hi => k i (h hi)

theorem ag_char {a s : Finset ι} {y z : Cube ι} (hs : s ⊆ a)
    (h : Ag a y z) : character s y = character s z := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (hs hi)]

theorem loc_congr {f : Cube ι → ℝ} {a s : Finset ι} {x w : Cube ι} (h : Ag s x w) :
    Loc f s a x ↔ Loc f s a w := by
  constructor
  · intro l y z hy hz
    exact l y z (fun i hi => (h i hi).trans (hy i hi))
      (fun i hi => (h i hi).trans (hz i hi))
  · intro l y z hy hz
    exact l y z (fun i hi => (h i hi).symm.trans (hy i hi))
      (fun i hi => (h i hi).symm.trans (hz i hi))

theorem mix_left (a : Finset ι) (u v : Cube ι) : Ag a (mix a u v) u := by
  intro i hi
  simp [mix, hi]

theorem mix_right {a b : Finset ι} {x u v : Cube ι}
    (hu : Ag (a ∩ b) x u) (hv : Ag (a ∩ b) x v) : Ag b (mix a u v) v := by
  intro i hi
  by_cases ha : i ∈ a
  · simpa [mix, ha] using
      (hu i (Finset.mem_inter.mpr ⟨ha, hi⟩)).symm.trans (hv i (Finset.mem_inter.mpr ⟨ha, hi⟩))
  · simp [mix, ha]

theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have ker (u v : Cube ι) :
      ∑ s : Finset ι, character s u * character s v =
        if u = v then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i, (1 + sign (u i) * sign (v i)) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
        simp only [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with he
        · subst v
          have h (i : ι) : 1 + sign (u i) * sign (u i) = 2 := by
            cases u i <;> norm_num [sign]
          simp [h, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
            by_contra! hh
            exact he (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hu : u i <;> cases hv : v i <;> simp_all [sign]
  calc
    _ = ∑ s : Finset ι, ∑ y : Cube ι,
        ((Fintype.card (Cube ι) : ℝ)⁻¹ * f y) * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [fourierCoeff, average, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y : Cube ι, ((Fintype.card (Cube ι) : ℝ)⁻¹ * f y) *
        (if y = x then (Fintype.card (Cube ι) : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, ker]
    _ = _ := by simp [mul_ite] <;> field_simp

theorem sep_split {f : Cube ι → ℝ} (hb : IsBoolean f)
    (a b : Finset ι) (cover : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ a ∨ s ⊆ b)
    (x : Cube ι) : Loc f (a ∩ b) a x ∨ Loc f (a ∩ b) b x := by
  classical
  let g (y : Cube ι) := ∑ s : Finset ι, if s ⊆ a then fourierCoeff f s * character s y else 0
  let h (y : Cube ι) := ∑ s : Finset ι, if s ⊆ a then 0 else fourierCoeff f s * character s y
  have he (y) : f y = g y + h y := by
    rw [← inversion f y]
    dsimp only [g, h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have hg (y z) (hh : Ag a y z) : g y = g z := by
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rw [ag_char hs hh]
    · rfl
  have hh (y z) (hk : Ag b y z) : h y = h z := by
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rfl
    · by_cases hz : fourierCoeff f s = 0
      · simp [hz]
      · rw [ag_char ((cover s hz).resolve_left hs) hk]
  by_cases hc : ∀ y z, Ag (a ∩ b) x y → Ag (a ∩ b) x z → g y = g z
  · right
    intro y z hy hz hyz
    rw [he y, he z, hc y z hy hz, hh y z hyz]
  left
  push Not at hc
  obtain ⟨u,v,hu,hv,hd⟩ := hc
  have rect (w t) (hw : Ag (a ∩ b) x w) (ht : Ag (a ∩ b) x t) :
      f (mix a w t) = g w + h t := by
    rw [he, hg _ _ (mix_left a w t), hh _ _ (mix_right hw ht)]
  have corners (w t) (hw : Ag (a ∩ b) x w) (ht : Ag (a ∩ b) x t) :
      g w + h t = -1 ∨ g w + h t = 1 := rect w t hw ht ▸ hb (mix a w t)
  intro y z hy hz hayz
  have hx : h y = h z := by
    rcases corners u y hu hy with h₁ | h₁ <;> rcases corners v y hv hy with h₂ | h₂ <;>
      rcases corners u z hu hz with h₃ | h₃ <;> rcases corners v z hv hz with h₄ | h₄ <;>
      first | exfalso; apply hd; linarith | linarith
  rw [he y, he z, hg y z hayz, hx]

theorem pinned_witness {f : Cube ι → ℝ} {a b : Finset ι} {x : Cube ι}
    (ha : Loc f (a ∩ b) a x) (hb : ¬ Loc f (a ∩ b) b x) :
    ∃ y, Ag b x y ∧ f x ≠ f y := by
  classical
  by_contra! h
  apply hb
  have pin (u : Cube ι) (hu : Ag (a ∩ b) x u) : f x = f u := by
    let w := mix a u x
    have hw : Ag b w x := mix_right hu (fun _ _ => rfl)
    have hsw : Ag (a ∩ b) x w := fun i hi => (hw i (Finset.mem_inter.mp hi).2).symm
    exact (h w (fun i hi => (hw i hi).symm)).trans
      (ha w u hsw hu (mix_left a u x))
  intro y z hy hz _
  exact (pin y hy).symm.trans (pin z hz)

theorem fiber_constant {f : Cube ι → ℝ} {b : Finset ι} {x y : Cube ι} (ha : Ag b x y)
    (step : ∀ i ∉ b, ∀ u v, Ag b x u → Ag b x v →
      (∀ j, j ≠ i → u j = v j) → f u = f v) : f x = f y := by
  classical
  let z (t : Finset ι) := mix t y x
  have onB (t : Finset ι) : Ag b x (z t) := by
    intro i hi
    by_cases h : i ∈ t <;> simp [z, mix, h, ha i hi]
  have h (t : Finset ι) : f x = f (z t) := by
    induction t using Finset.induction_on with
    | empty =>
      have hz : z ∅ = x := by funext j; simp [z, mix]
      rw [hz]
    | @insert i t _ ih =>
      refine ih.trans ?_
      have rest (j : ι) (hj : j ≠ i) : z t j = z (insert i t) j := by simp [z, mix, hj]
      by_cases hi : i ∈ b
      · apply congrArg f
        ext j
        by_cases hj : j = i
        · subst j
          exact (onB t i hi).symm.trans (onB (insert i t) i hi)
        · exact rest j hj
      · exact step i hi _ _ (onB t) (onB _) rest
  have hz : z Finset.univ = y := by funext j; simp [z, mix]
  simpa only [hz] using h Finset.univ

variable {E V : Type*} [Fintype E] [Fintype V]

theorem unique_missing (o : E → V) (hj : Function.Injective o)
    (count : Fintype.card V = Fintype.card E + 1) : ∃! v, ∀ e, o e ≠ v := by
  classical
  let t := Finset.univ.image o
  have ht : t.card = Fintype.card E := Finset.card_image_of_injective _ hj
  have hc : tᶜ.card = 1 := by rw [Finset.card_compl, ht, count]; omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
  have iff' (w : V) : (∀ e, o e ≠ w) ↔ w = v := by
    have he : w ∈ tᶜ ↔ w = v := by rw [hv, Finset.mem_singleton]
    simpa [t] using he
  exact ⟨v,(iff' v).mpr rfl,fun w hw => (iff' w).mp hw⟩

theorem cut_partition {f : Cube ι → ℝ} (hb : IsBoolean f)
    (up dn : E → V) (bag : V → Finset ι) (lo hi : E → Finset ι)
    (count : Fintype.card V = Fintype.card E + 1) (distinct : Function.Injective dn)
    (cover : ∀ e s, fourierCoeff f s ≠ 0 → s ⊆ lo e ∨ s ⊆ hi e)
    (sepUp : ∀ e, lo e ∩ hi e ⊆ bag (up e)) (sepDn : ∀ e, lo e ∩ hi e ⊆ bag (dn e))
    (siblings : ∀ e d, e ≠ d → up e = up d → lo d ⊆ hi e)
    (nested : ∀ e d, up e = dn d → hi d ⊆ hi e)
    (branches : ∀ v i, i ∉ bag v → (∀ s, fourierCoeff f s ≠ 0 → i ∉ s) ∨
      ∃ e, (v = up e ∧ i ∉ hi e) ∨ (v = dn e ∧ i ∉ lo e)) :
    ∃ sink : Cube ι → V, ∀ x y, Ag (bag (sink x)) x y →
        sink x = sink y ∧ f x = f y := by
  classical
  let sep (e : E) := lo e ∩ hi e
  let A (x : Cube ι) (e : E) := ¬ Loc f (sep e) (hi e) x
  let out (x : Cube ι) (e : E) := if A x e then up e else dn e
  have split (x e) := sep_split hb (lo e) (hi e) (cover e) x
  have prevent (x e d) (he : A x e) (b : Finset ι) (hsub : b ⊆ hi e)
      (hs : sep d ⊆ b) (hd : Loc f (sep d) b x) : False := by
    obtain ⟨y,hy,hn⟩ := pinned_witness ((split x e).resolve_right he) he
    have hh := ag_mono hsub hy
    exact hn (hd x y (fun _ _ => rfl) (ag_mono hs hh) hh)
  have inj (x) : Function.Injective (out x) := by
    intro e d h
    by_contra ne
    by_cases he : A x e <;> by_cases hd : A x d <;> simp [out, he, hd] at h
    · exact prevent x e d he _ (siblings e d ne h) Finset.inter_subset_left
        ((split x d).resolve_right hd)
    · exact prevent x e d he _ (nested e d h) Finset.inter_subset_right (not_not.mp hd)
    · exact prevent x d e hd _ (nested d e h.symm) Finset.inter_subset_right (not_not.mp he)
    · exact ne (distinct h)
  have hu (x) := unique_missing (out x) (inj x) count
  let sink (x : Cube ι) := Classical.choose (hu x)
  have spec (x) : (∀ e, out x e ≠ sink x) ∧
      ∀ v, (∀ e, out x e ≠ v) → v = sink x := Classical.choose_spec (hu x)
  refine ⟨sink, ?_⟩
  intro x y hxy
  have same (e : E) (h : sep e ⊆ bag (sink x)) : out x e = out y e := by
    have hA : A x e ↔ A y e := not_congr (loc_congr (ag_mono h hxy))
    simp only [out, hA]
  constructor
  · apply (spec y).2
    intro e he
    apply (spec x).1 e
    by_cases ha : A y e
    · have hp : up e = sink x := by simpa [out, ha] using he
      exact (same e (hp ▸ sepUp e)).trans he
    · have hp : dn e = sink x := by simpa [out, ha] using he
      exact (same e (hp ▸ sepDn e)).trans he
  apply fiber_constant hxy
  intro i hiB u v huu hvv rest
  rcases branches (sink x) i hiB with hg | ⟨e, ⟨hv, hi'⟩ | ⟨hv, hi'⟩⟩
  · rw [← inversion f u, ← inversion f v]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : fourierCoeff f s = 0
    · simp [hz]
    · rw [ag_char (a := s) (Finset.Subset.rfl) (show Ag s u v from
        fun j hj => rest j (fun eq => hg s hz (eq ▸ hj)))]
  · have hs : sep e ⊆ bag (sink x) := hv ▸ sepUp e
    have hn : ¬ A x e := fun ha => (spec x).1 e (by simpa [out, ha] using hv.symm)
    exact (show Loc f (sep e) (hi e) x from not_not.mp hn) u v
      (ag_mono hs huu) (ag_mono hs hvv) (fun j hj => rest j (fun eq => hi' (eq ▸ hj)))
  · have hs : sep e ⊆ bag (sink x) := hv ▸ sepDn e
    have ha : A x e := Classical.byContradiction (fun hn =>
      (spec x).1 e ((show out x e = dn e from if_neg hn).trans hv.symm))
    exact ((split x e).resolve_right ha) u v (ag_mono hs huu) (ag_mono hs hvv)
      (fun j hj => rest j (fun eq => hi' (eq ▸ hj)))

end
end CutTree

namespace SinkCylinder

open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def toggle (i : ι) (x : Cube ι) : Cube ι := fun j => if j = i then !(x j) else x j

theorem twice (i : ι) (x : Cube ι) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_sign (i : ι) (x : Cube ι) : sign (toggle i x i) = -sign (x i) := by
  cases h : x i <;> norm_num [toggle, sign, h]

theorem fixed_agree {b : Finset ι} {i : ι} (hi : i ∉ b) (x : Cube ι) :
    ∀ j ∈ b, x j = toggle i x j := by
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [toggle, h]

theorem cancel_toggle (i : ι) (g : Cube ι → ℝ)
    (h : ∀ x, g (toggle i x) = -g x) : ∑ x, g x = 0 := by
  let e : Cube ι ≃ Cube ι := ⟨toggle i, toggle i, twice i, twice i⟩
  have hh := e.sum_comp g
  change ∑ x, g (toggle i x) = ∑ x, g x at hh
  simp only [h, Finset.sum_neg_distrib] at hh
  linarith

def Y (B : Cube ι → Finset ι) (i : ι) (x : Cube ι) : ℝ :=
  if i ∈ B x then sign (x i) else 0

def Stable (B : Cube ι → Finset ι) : Prop :=
  ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y

theorem replace_free (B : Cube ι → Finset ι) (hB : Stable B) (i : ι) (H : Cube ι → ℝ)
    (hh : ∀ x, i ∉ B x → H (toggle i x) = H x) :
    ∑ x, H x * Y B i x = ∑ x, H x * sign (x i) := by
  have unfix (x : Cube ι) (hx : i ∉ B x) : B (toggle i x) = B x :=
    (hB x _ (fixed_agree hx x)).symm
  have hz := cancel_toggle i (fun x => H x * Y B i x - H x * sign (x i)) (by
    intro x
    by_cases hx : i ∈ B x
    · have hy : i ∈ B (toggle i x) := by
        by_contra hn
        have he := unfix (toggle i x) hn
        rw [twice] at he
        exact hn (he ▸ hx)
      simp [Y, hx, hy]
    · simp [Y, unfix x hx, hx, hh x hx, toggle_sign])
  simpa only [Finset.sum_sub_distrib, sub_eq_zero] using hz

theorem cross_zero (B : Cube ι → Finset ι) (hB : Stable B) {i j : ι} (hij : i ≠ j) :
    ∑ x, Y B i x * Y B j x = 0 := by
  calc
    _ = ∑ x, Y B i x * sign (x j) := replace_free B hB j (Y B i) (by
      intro x hx
      have he := hB x _ (fixed_agree hx x)
      unfold Y
      rw [← he]
      simp only [toggle, if_neg hij])
    _ = ∑ x : Cube ι, sign (x j) * Y B i x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : Cube ι, sign (x j) * sign (x i) :=
      replace_free B hB i (fun x => sign (x j)) (by
        intro x _
        simp [toggle, hij.symm])
    _ = 0 := cancel_toggle i _ (by
      intro x
      change sign (toggle i x j) * sign (toggle i x i) = -(sign (x j) * sign (x i))
      rw [toggle_sign]
      simp [toggle, hij.symm])

theorem score_second_moment (B : Cube ι → Finset ι) (hB : Stable B) (r : ι → ℝ) :
    (∑ x : Cube ι, (∑ i, r i * Y B i x) ^ 2) =
      ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := by
  have diag (i : ι) (x : Cube ι) : Y B i x * Y B i x = if i ∈ B x then 1 else 0 := by
    by_cases h : i ∈ B x <;> cases hv : x i <;> norm_num [Y, h, sign, hv]
  have moment (x : Cube ι) : (∑ i, r i * Y B i x) ^ 2 =
      ∑ i, ∑ j, (r i * r j) * (Y B i x * Y B j x) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i, ∑ j, (r i * r j) * (∑ x, Y B i x * Y B j x) := by
      simp only [moment]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i, (r i * r i) * (∑ x : Cube ι, if i ∈ B x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [diag]
      · intro j _ hji
        rw [cross_zero B hB hji.symm, mul_zero]
      · simp
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ i ∈ B x, (r i * r i) * (if i ∈ B x then (1 : ℝ) else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ (B x))
          intro i _ hn
          simp [hn]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi, pow_two]

theorem weighted_bound {f : Cube ι → ℝ} (hb : IsBoolean f) (B : Cube ι → Finset ι)
    (closed : ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y ∧ f x = f y)
    (r : ι → ℝ) (D : ℝ) (cost : ∀ x, (∑ i ∈ B x, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  let N : ℝ := Fintype.card (Cube ι)
  have hN : 0 < N := by dsimp [N]; positivity
  let R (x : Cube ι) := ∑ i, r i * Y B i x
  let z := ∑ i, fourierCoeff f {i} * r i
  have hB : Stable B := fun x y h => (closed x y h).1
  have co (i : ι) : N * fourierCoeff f {i} = ∑ x, f x * sign (x i) := by
    change N * (N⁻¹ * ∑ x, f x * character {i} x) = _
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    simp [character]
  have h1 : ∑ x, f x * R x = N * z := by
    calc
      _ = ∑ x, ∑ i, r i * (f x * Y B i x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [R]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, r i * (∑ x, f x * Y B i x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ i, N * (fourierCoeff f {i} * r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [replace_free B hB i f (fun x hx => (closed x _ (fixed_agree hx x)).2.symm), ← co i]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h2 : ∑ x, R x ^ 2 ≤ N * D := calc
    _ = ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := score_second_moment B hB r
    _ ≤ ∑ _x : Cube ι, D := Finset.sum_le_sum fun x _ => cost x
    _ = _ := by simp [N, nsmul_eq_mul]
  have he (x : Cube ι) : (R x - z * f x)^2 = (R x ^ 2 - (2*z) * (f x * R x)) + z^2 := by
    rcases hb x with h | h <;> rw [h] <;> ring
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun (x : Cube ι) _ => sq_nonneg (R x - z * f x))
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change 0 ≤ (∑ x, R x ^ 2) - (2*z) * (N*z) + N*z^2 at hs
  change z ^ 2 ≤ D
  apply le_of_not_gt
  intro hn
  nlinarith only [hs, h2, mul_pos hN (sub_pos.mpr hn)]

end
end SinkCylinder

namespace CutTree

open Classical
noncomputable section

variable {ι E V : Type*} [Fintype ι] [Fintype E] [Fintype V]

theorem tree_weighted {f : Cube ι → ℝ} (hb : IsBoolean f)
    (up dn : E → V) (bag : V → Finset ι) (below : E → V → Prop)
    (count : Fintype.card V = Fintype.card E + 1) (distinct : Function.Injective dn)
    (siblings : ∀ e d, e ≠ d → up e = up d → ∀ w, below d w → ¬ below e w)
    (nested : ∀ e d, up e = dn d → ∀ w, below e w → below d w)
    (firstEdge : ∀ v w, v ≠ w → ∃ e,
      (v = up e ∧ below e w) ∨ (v = dn e ∧ ¬ below e w))
    (running : ∀ e u v i, below e u → ¬ below e v → i ∈ bag u → i ∈ bag v →
      i ∈ bag (up e) ∧ i ∈ bag (dn e))
    (cover : ∀ s, fourierCoeff f s ≠ 0 → ∃ w, s ⊆ bag w)
    (r : ι → ℝ) (D : ℝ) (cost : ∀ w, (∑ i ∈ bag w, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  let lo (e : E) := Finset.univ.filter (fun i => ∃ w, below e w ∧ i ∈ bag w)
  let hi (e : E) := Finset.univ.filter (fun i => ∃ w, ¬ below e w ∧ i ∈ bag w)
  have low (e i) : i ∈ lo e ↔ ∃ w, below e w ∧ i ∈ bag w := by simp [lo]
  have high (e i) : i ∈ hi e ↔ ∃ w, ¬ below e w ∧ i ∈ bag w := by simp [hi]
  have sep (e i) (h : i ∈ lo e ∩ hi e) : i ∈ bag (up e) ∧ i ∈ bag (dn e) := by
    obtain ⟨hl,hh⟩ := Finset.mem_inter.mp h
    obtain ⟨u,hu,hiu⟩ := (low e i).mp hl
    obtain ⟨v,hv,hiv⟩ := (high e i).mp hh
    exact running e u v i hu hv hiu hiv
  have cert : ∃ sink : Cube ι → V, ∀ x y, Ag (bag (sink x)) x y →
      sink x = sink y ∧ f x = f y := by
    apply cut_partition hb up dn bag lo hi count distinct
    · intro e s hs
      obtain ⟨w,hw⟩ := cover s hs
      by_cases h : below e w
      · exact Or.inl (fun i hi' => (low e i).mpr ⟨w,h,hw hi'⟩)
      · exact Or.inr (fun i hi' => (high e i).mpr ⟨w,h,hw hi'⟩)
    · exact fun e i h => (sep e i h).1
    · exact fun e i h => (sep e i h).2
    · intro e d ne eq i h
      obtain ⟨w,hw,hiw⟩ := (low d i).mp h
      exact (high e i).mpr ⟨w,siblings e d ne eq w hw,hiw⟩
    · intro e d eq i h
      obtain ⟨w,hw,hiw⟩ := (high d i).mp h
      exact (high e i).mpr ⟨w,fun he => hw (nested e d eq w he),hiw⟩
    · intro v i hbv
      by_cases h : ∀ s, fourierCoeff f s ≠ 0 → i ∉ s
      · exact Or.inl h
      right
      push Not at h
      obtain ⟨s,hs,his⟩ := h
      obtain ⟨w,hw⟩ := cover s hs
      have hiw : i ∈ bag w := hw his
      have hne : v ≠ w := by rintro rfl; exact hbv hiw
      obtain ⟨e, ⟨eq,he⟩ | ⟨eq,he⟩⟩ := firstEdge v w hne
      · refine ⟨e, Or.inl ⟨eq, ?_⟩⟩
        intro hh
        apply hbv
        rw [eq]
        exact (sep e i (Finset.mem_inter.mpr ⟨(low e i).mpr ⟨w,he,hiw⟩,hh⟩)).1
      · refine ⟨e, Or.inr ⟨eq, ?_⟩⟩
        intro hl
        apply hbv
        rw [eq]
        exact (sep e i (Finset.mem_inter.mpr ⟨hl,(high e i).mpr ⟨w,he,hiw⟩⟩)).2
  obtain ⟨sink,h⟩ := cert
  exact SinkCylinder.weighted_bound hb (fun x => bag (sink x))
    (fun x y ha => ⟨congrArg bag (h x y ha).1, (h x y ha).2⟩) r D (fun x => cost (sink x))

theorem three_bag_weighted {f : Cube ι → ℝ} (hb : IsBoolean f)
    (a m c : Finset ι) (join : a ∩ c ⊆ m)
    (cover : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ a ∨ s ⊆ m ∨ s ⊆ c)
    (r : ι → ℝ) (D : ℝ) (ha : (∑ i ∈ a, r i ^ 2) ≤ D)
    (hm : (∑ i ∈ m, r i ^ 2) ≤ D) (hc : (∑ i ∈ c, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  let bag : Fin 3 → Finset ι := ![a,m,c]
  let up : Fin 2 → Fin 3 := fun _ => 1
  let dn : Fin 2 → Fin 3 := ![0,2]
  let below (e : Fin 2) (w : Fin 3) := w = dn e
  have hd : Function.Injective dn := by
    intro e d h
    fin_cases e <;> fin_cases d <;> first | rfl | norm_num [dn] at h
  refine tree_weighted hb up dn bag below (by decide) hd ?_ ?_ ?_ ?_ ?_ r D ?_
  · intro e d hne _ w hw hh
    exact hne (hd (hh.symm.trans hw))
  · intro e d he
    fin_cases d <;> norm_num [up,dn] at he
  · dsimp only [up, dn, below]
    decide
  · intro e u v i hu hv iu iv
    change u = dn e at hu
    subst u
    have bridge (h₁ : i ∈ a) (h₂ : i ∈ c) := join (Finset.mem_inter.mpr ⟨h₁,h₂⟩)
    fin_cases e <;> fin_cases v <;> simp_all [bag, up, dn, below] <;> exact bridge ‹_› ‹_›
  · intro s hs
    rcases cover s hs with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · intro w
    fin_cases w
    · exact ha
    · exact hm
    · exact hc

end
end CutTree



end Problem
