import StapledonEhrhart.Witness

/-!
# Lattice points of mP

`mem_iff`: a lattice point v lies in mP exactly when it satisfies the 16 facet inequalities of the
cone over P (`InCone`: six for Q, five for each block of R) and has height m. The inclusion uses
that the cone is convex and contains the vertices; the converse writes v explicitly as a
nonnegative combination of the 17 vertices (`weights`).
-/

namespace Stapledon122

open Finset Matrix
open scoped Pointwise

/-- The cone over Q, by its six facet inequalities (x = q (inl i), w = q (inr 0), h = q (inr 1)). -/
def InConeQ {R : Type} [Ring R] [LinearOrder R] (q : Fin 3 ⊕ Fin 2 → R) : Prop :=
  0 ≤ q (.inr 0) + q (.inr 1) ∧
  0 ≤ q (.inr 1) - q (.inr 0) - (q (.inl 0) + q (.inl 1) + q (.inl 2)) ∧
  0 ≤ q (.inr 1) - q (.inr 0) + 2 * (q (.inl 0) + q (.inl 1) + q (.inl 2)) ∧
  ∀ i : Fin 3, 6 * q (.inl i) ≤ q (.inr 1) - q (.inr 0) + 2 * (q (.inl 0) + q (.inl 1) + q (.inl 2))

/-- The cone over one five-coordinate block of R: every a_j = c_j + c_{j-1} is nonnegative. -/
def InConeR {R : Type} [Ring R] [LinearOrder R] (c : Fin 5 → R) : Prop :=
  ∀ j : Fin 5, 0 ≤ c j + c (j - 1)

/-- The cone over P. -/
def InCone {R : Type} [Ring R] [LinearOrder R] (v : Idx → R) : Prop :=
  InConeQ (fun i => v (.inl i)) ∧ InConeR (fun j => v (.inr (.inl j))) ∧
    InConeR (fun j => v (.inr (.inr j)))

/-- General: a nonnegative combination of points of s with total weight m lies in m • conv s. -/
theorem mem_smul_convexHull_of_weights {E K : Type} [AddCommGroup E] [Module ℝ E] [Fintype K]
    [Nonempty K] (s : Set E) (p : K → E) (hp : ∀ k, p k ∈ s) (lam : K → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (m : ℝ) (hsum : ∑ k, lam k = m) :
    (∑ k, lam k • p k) ∈ m • convexHull ℝ s := by
  classical
  have hm₀ : 0 ≤ m := by
    rw [← hsum]
    exact Finset.sum_nonneg fun k _ => hlam k
  by_cases hm : m = 0
  · have hz (k : K) : lam k = 0 := by
      have hk : lam k ≤ ∑ j, lam j :=
        Finset.single_le_sum (fun j _ => hlam j) (Finset.mem_univ k)
      linarith [hlam k]
    obtain ⟨k⟩ := ‹Nonempty K›
    refine ⟨p k, subset_convexHull ℝ s (hp k), ?_⟩
    simp [hm, hz]
  · refine ⟨∑ k, (lam k / m) • p k, ?_, ?_⟩
    · apply (convex_convexHull ℝ s).sum_mem
      · intro k _
        exact div_nonneg (hlam k) hm₀
      · rw [← Finset.sum_div, hsum, div_self hm]
      · intro k _
        exact subset_convexHull ℝ s (hp k)
    · change m • (∑ k, (lam k / m) • p k) = ∑ k, lam k • p k
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_smul, show m * (lam k / m) = lam k by field_simp [hm] <;> ring]

/-- Real weights of a point of the cone over P on the 17 vertices. -/
noncomputable def weights (y : Idx → ℝ) : VIdx → ℝ :=
  let x := fun i : Fin 3 => y (.inl (.inl i))
  let w := y (.inl (.inr 0))
  let h := y (.inl (.inr 1))
  let s := (h - w + 2 * (x 0 + x 1 + x 2)) / 6
  let κ := fun i : Fin 3 => s - x i
  let ν0 := min (κ 0) s
  let ν1 := min (κ 1) (s - ν0)
  let ν : Fin 3 → ℝ := ![ν0, ν1, s - ν0 - ν1]
  fun k => match k with
  | Sum.inl _ => (w + h) / 2
  | Sum.inr (Sum.inl (Sum.inl i)) => κ i - ν i
  | Sum.inr (Sum.inl (Sum.inr i)) => ν i
  | Sum.inr (Sum.inr (Sum.inl k)) => (y (.inr (.inl k)) + y (.inr (.inl (k - 1)))) / 2
  | Sum.inr (Sum.inr (Sum.inr k)) => (y (.inr (.inr k)) + y (.inr (.inr (k - 1)))) / 2

private theorem allocation_bounds (s a b c : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : s ≤ a + b + c) :
    let u := min a s
    let v := min b (s - u)
    (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ v ∧ v ≤ b) ∧ (0 ≤ s - u - v ∧ s - u - v ≤ c) := by
  dsimp only
  simp only [min_def]
  split_ifs <;> (repeat' apply And.intro) <;> linarith

theorem weights_nonneg (y : Idx → ℝ) (hy : InCone y) (k : VIdx) : 0 ≤ weights y k := by
  obtain ⟨⟨hw, ht, hs, hk⟩, hc, hd⟩ := hy
  let x (i : Fin 3) := y (.inl (.inl i))
  let s := (y (.inl (.inr 1)) - y (.inl (.inr 0)) + 2 * (x 0 + x 1 + x 2)) / 6
  let a (i : Fin 3) := s - x i
  have hs' : 0 ≤ s := by
    dsimp [s, x]
    linarith only [hs]
  have ha (i : Fin 3) : 0 ≤ a i := by
    dsimp [a, s, x]
    linarith only [hk i]
  have ht' : s ≤ a 0 + a 1 + a 2 := by
    dsimp [a, s, x]
    linarith only [ht]
  obtain ⟨h0, h1, h2⟩ :=
    allocation_bounds s (a 0) (a 1) (a 2) hs' (ha 0) (ha 1) (ha 2) ht'
  rcases k with u | ((i | i) | (j | j))
  · exact div_nonneg hw (by norm_num : (0 : ℝ) ≤ 2)
  · fin_cases i
    · exact sub_nonneg.mpr h0.2
    · exact sub_nonneg.mpr h1.2
    · exact sub_nonneg.mpr h2.2
  · fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
  · exact div_nonneg (hc j) (by norm_num : (0 : ℝ) ≤ 2)
  · exact div_nonneg (hd j) (by norm_num : (0 : ℝ) ≤ 2)

private theorem sum3_eval {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ] <;> ac_rfl

private theorem sum5_eval {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ] <;> ac_rfl

private theorem vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private theorem vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private theorem vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

local macro "expand_weights" : tactic =>
  `(tactic| simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum3_eval, sum5_eval,
    Function.comp_apply, weights, vec3_zero, vec3_one, vec3_two,
    show (0 : Fin 5) - 1 = 4 by decide, show (1 : Fin 5) - 1 = 0 by decide,
    show (2 : Fin 5) - 1 = 1 by decide, show (3 : Fin 5) - 1 = 2 by decide,
    show (4 : Fin 5) - 1 = 3 by decide])

theorem weights_sum (y : Idx → ℝ) :
    ∑ k, weights y k = y (.inl (.inr 1)) + ∑ j, y (.inr (.inl j)) + ∑ j, y (.inr (.inr j)) := by
  expand_weights
  ring

private theorem entry_zero (k : VIdx) (i : Idx) (h : vert k i = 0) :
    toReal (vert k) i = 0 := by simp [toReal, h]

private theorem entry_one (k : VIdx) (i : Idx) (h : vert k i = 1) :
    toReal (vert k) i = 1 := by simp [toReal, h]

private theorem entry_neg_one (k : VIdx) (i : Idx) (h : vert k i = -1) :
    toReal (vert k) i = -1 := by simp [toReal, h]

set_option maxHeartbeats 4000000 in
theorem weights_comb (y : Idx → ℝ) : ∑ k, weights y k • toReal (vert k) = y := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;>
    expand_weights <;>
    simp (disch := decide) only [entry_zero, entry_one, entry_neg_one, mul_zero,
      mul_one, add_zero, zero_add] <;> ring <;> rfl

private def height {R : Type} [AddCommMonoid R] (y : Idx → R) : R :=
  y (.inl (.inr 1)) + ∑ j, y (.inr (.inl j)) + ∑ j, y (.inr (.inr j))

private theorem height_cast (v : Idx → ℤ) : height (toReal v) = ((height v : ℤ) : ℝ) := by
  simp [height, toReal]

private theorem cone_cast (v : Idx → ℤ) : InCone (toReal v) ↔ InCone v := by
  have hle (a b : ℤ) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  simp only [InCone, InConeQ, InConeR, toReal, hle, Int.cast_zero, Int.cast_add,
    Int.cast_sub, Int.cast_mul] <;> norm_num

private theorem height_mix (a b : ℝ) (u v : Idx → ℝ) :
    height (a • u + b • v) = a * height u + b * height v := by
  simp only [height, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private theorem cone_mix {u v : Idx → ℝ} (hu : InCone u) (hv : InCone v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : InCone (a • u + b • v) := by
  obtain ⟨⟨p, q, r, t⟩, c, d⟩ := hu
  obtain ⟨⟨p', q', r', t'⟩, c', d'⟩ := hv
  simp only [InCone, InConeQ, InConeR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨?_, ?_, ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
  · nlinarith only [mul_nonneg ha p, mul_nonneg hb p']
  · nlinarith only [mul_nonneg ha q, mul_nonneg hb q']
  · nlinarith only [mul_nonneg ha r, mul_nonneg hb r']
  · nlinarith only [mul_le_mul_of_nonneg_left (t i) ha, mul_le_mul_of_nonneg_left (t' i) hb]
  · nlinarith only [mul_nonneg ha (c i), mul_nonneg hb (c' i)]
  · nlinarith only [mul_nonneg ha (d i), mul_nonneg hb (d' i)]

set_option maxRecDepth 4096 in
private theorem vertex_data (k : VIdx) : InCone (vert k) ∧ height (vert k) = 1 := by
  unfold InCone InConeQ InConeR height
  rcases k with u | ((i | i) | (i | i))
  · cases u
    decide
  all_goals fin_cases i <;> decide

/-- Every vertex lies in the convex set {y | InCone y ∧ height y = 1}. -/
theorem convexHull_subset :
    polytope VW ⊆ {y : Idx → ℝ | InCone y ∧
      y (.inl (.inr 1)) + ∑ j, y (.inr (.inl j)) + ∑ j, y (.inr (.inr j)) = 1} := by
  apply convexHull_min
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ univ.image vert at hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hc, hh⟩ := vertex_data k
    refine ⟨(cone_cast _).mpr hc, ?_⟩
    change height (toReal (vert k)) = 1
    simp only [height_cast, hh, Int.cast_one]
  · rintro u ⟨hu, hhu⟩ v ⟨hv, hhv⟩ a b ha hb hab
    refine ⟨cone_mix hu hv ha hb, ?_⟩
    change height u = 1 at hhu
    change height v = 1 at hhv
    change height (a • u + b • v) = 1
    simpa only [height_mix, hhu, hhv, mul_one] using hab

theorem dot_ℓW (v : Idx → ℤ) :
    ℓW ⬝ᵥ v = v (.inl (.inr 1)) + ∑ j, v (.inr (.inl j)) + ∑ j, v (.inr (.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type, ℓW, Fin.sum_univ_succ, add_assoc] <;> ring

/-- Lattice points of mP are the lattice points of the cone over P at height m. -/
theorem mem_iff (v : Idx → ℤ) (m : ℕ) :
    toReal v ∈ (m : ℝ) • polytope VW ↔ InCone v ∧ ℓW ⬝ᵥ v = m := by
  constructor
  · rintro ⟨y, hy, hv⟩
    change (m : ℝ) • y = toReal v at hv
    obtain ⟨hc, hh⟩ := convexHull_subset hy
    change height y = 1 at hh
    have hc' : InCone ((m : ℝ) • y) := by
      simpa using cone_mix hc hc (a := (m : ℝ)) (b := 0) (by positivity) (le_refl 0)
    have hh' : height ((m : ℝ) • y) = (m : ℝ) := by
      simpa [hh] using height_mix (m : ℝ) 0 y y
    rw [hv] at hc' hh'
    refine ⟨(cone_cast v).mp hc', ?_⟩
    rw [dot_ℓW]
    change height v = (m : ℤ)
    rw [height_cast] at hh'
    exact_mod_cast hh'
  · rintro ⟨hc, hh⟩
    rw [dot_ℓW] at hh
    change height v = (m : ℤ) at hh
    have hh' : height (toReal v) = (m : ℝ) := by
      rw [height_cast]
      exact_mod_cast hh
    have hp (k : VIdx) : toReal (vert k) ∈ toReal '' (VW : Set (Idx → ℤ)) :=
      ⟨vert k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, rfl⟩
    rw [← weights_comb (toReal v)]
    exact mem_smul_convexHull_of_weights _ _ hp _ (weights_nonneg _ ((cone_cast v).mpr hc)) _
      ((weights_sum _).trans hh')

end Stapledon122
