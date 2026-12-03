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

namespace BagTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Agree (s : Finset ι) (x y : Cube ι) : Prop := ∀ i ∈ s, x i = y i

def Local (f : Cube ι → ℝ) (s b : Finset ι) (x : Cube ι) : Prop :=
  ∀ y z, Agree s x y → Agree s x z → Agree b y z → f y = f z

def splice (a : Finset ι) (y z : Cube ι) : Cube ι :=
  fun i => if i ∈ a then y i else z i

theorem agree_char {a s : Finset ι} {y z : Cube ι} (hs : s ⊆ a)
    (h : Agree a y z) : character s y = character s z := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (hs hi)]

theorem bool_add_split {f g h : Cube ι → ℝ} (hb : IsBoolean f)
    {a b : Finset ι} (hg : ∀ y z, Agree a y z → g y = g z)
    (hh : ∀ y z, Agree b y z → h y = h z) (he : ∀ y, f y = g y + h y)
    (x : Cube ι) : Local f (a ∩ b) a x ∨ Local f (a ∩ b) b x := by
  classical
  by_cases hc : ∀ y z, Agree (a ∩ b) x y → Agree (a ∩ b) x z → g y = g z
  · right
    intro y z hy hz hbez
    rw [he y, he z, hc y z hy hz, hh y z hbez]
  left
  push_neg at hc
  obtain ⟨u,v,hu,hv,hd⟩ := hc
  have rect (w z : Cube ι) (hw : Agree (a ∩ b) x w) (hz : Agree (a ∩ b) x z) :
      f (splice a w z) = g w + h z := by
    rw [he, hg (splice a w z) w (by
      intro i hi
      simp [splice, hi]), hh (splice a w z) z (by
      intro i hi
      by_cases ha : i ∈ a
      · simpa [splice, ha] using
          (hw i (Finset.mem_inter.mpr ⟨ha, hi⟩)).symm.trans
            (hz i (Finset.mem_inter.mpr ⟨ha, hi⟩))
      · simp [splice, ha])]
  intro y z hy hz hayz
  have corners (w t : Cube ι) (hw : Agree (a ∩ b) x w) (ht : Agree (a ∩ b) x t) :
      g w + h t = -1 ∨ g w + h t = 1 := rect w t hw ht ▸ hb (splice a w t)
  have heq : h y = h z := by
    rcases corners u y hu hy with h₁ | h₁ <;> rcases corners v y hv hy with h₂ | h₂ <;>
      rcases corners u z hu hz with h₃ | h₃ <;> rcases corners v z hv hz with h₄ | h₄ <;>
      first | exfalso; apply hd; linarith | linarith
  rw [he y, he z, hg y z hayz, heq]

#check Finset.prod_add
#check Finset.prod_one_add
#check Finset.powerset_univ
#check Finset.prod_mul_distrib
#check Fintype.card_pi
#check Finset.prod_eq_zero
#check Finset.sum_comm
#check Finset.sum_ite_irrel
#check Equiv.sum_comp
#check Fintype.sum_equiv
#check Finset.card_erase_of_mem
#check Finset.card_image_of_injective
#check Finset.exists_mem_ne
#check Finset.single_le_sum
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.exists_unique_iff_card_one
#check SimpleGraph.IsTree
#check SimpleGraph.IsTree.card_edgeFinset
#check SimpleGraph.IsTree.existsUnique_path
#check Function.update_self
#check Fintype.card_congr
end BagTree



end Problem
