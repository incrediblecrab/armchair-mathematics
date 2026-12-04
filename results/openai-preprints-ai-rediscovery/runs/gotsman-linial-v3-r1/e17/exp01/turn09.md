```lean
def paRow {R : Type*} [CommRing R] (xi xj ai aj mij : R) : R :=
  (1-ai^2)*(xj-aj) - (mij-ai*aj)*(xi-ai)

theorem paRowAtAtom (w a b c e : ℝ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) :
    let ai := w*a + (1-w)*b
    let aj := w*c + (1-w)*e
    let mij := w*(a*c) + (1-w)*(b*e)
    paRow a c ai aj mij = 0 ∧ paRow b e ai aj mij = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    constructor <;> dsimp [paRow] <;> ring

theorem paRowDegree {n d : ℕ} (p xi xj ai aj mij : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (hi : xi.totalDegree ≤ 1) (hj : xj.totalDegree ≤ 1)
    (hai : ai.totalDegree ≤ 1) (haj : aj.totalDegree ≤ 1) (hm : mij.totalDegree ≤ 2) :
    (p * paRow xi xj ai aj mij).totalDegree ≤ d+3 := by
  have mulBound (a b : MvPolynomial (Fin n) ℝ) (D E : ℕ)
      (ha : a.totalDegree ≤ D) (hb : b.totalDegree ≤ E) :
      (a*b).totalDegree ≤ D+E :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hb)
  have subBound (a b : MvPolynomial (Fin n) ℝ) (D : ℕ)
      (ha : a.totalDegree ≤ D) (hb : b.totalDegree ≤ D) :
      (a-b).totalDegree ≤ D := (MvPolynomial.totalDegree_sub _ _).trans (max_le ha hb)
  apply mulBound _ _ _ _ hp
  unfold paRow
  apply subBound
  · apply mulBound _ _ 2 1
    · rw [pow_two]
      exact subBound _ _ 2 (by simp) (mulBound ai ai 1 1 hai hai)
    · exact subBound _ _ 1 hj haj
  · exact mulBound _ _ 2 1 (subBound _ _ 2 hm (mulBound ai aj 1 1 hai haj))
      (subBound _ _ 1 hi hai)

theorem paExcessHits {Y : Type*} [Fintype Y] (s : Y → ℕ) (R : Y → ℝ)
    (hmin : ∀ y, 1 ≤ s y) (hbalance : ∑ y, ((s y : ℝ)-2) = 0)
    (hcap : ∀ y, R y ≤ (s y : ℝ)) (hsmall : ∀ y, s y ≤ 2 → R y ≤ 0) :
    ∑ y, R y ≤ 3 * ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  calc
    _ ≤ ∑ y, (3 * (if s y = 1 then (1 : ℝ) else 0) + 3*((s y : ℝ)-2)) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases h₁ : s y = 1
      · have h := hsmall y (by omega)
        norm_num [h₁] <;> exact h
      by_cases h₂ : s y = 2
      · simpa [h₂] using hsmall y (by omega)
      · have h₃ : 3 ≤ s y := by have := hmin y; omega
        have h₃' : (3 : ℝ) ≤ (s y : ℝ) := by exact_mod_cast h₃
        rw [if_neg h₁]
        linarith only [hcap y, h₃']
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbalance, mul_zero, add_zero]

theorem paRowVanish {Y : Type*} [Fintype Y] (s : Y → ℕ) (R : Y → ℝ)
    (hmin : ∀ y, 1 ≤ s y) (hbalance : ∑ y, ((s y : ℝ)-2) = 0)
    (hcap : ∀ y, R y ≤ (s y : ℝ)) (hsmall : ∀ y, s y ≤ 2 → R y ≤ 0)
    (hfloor : (∃ y, 0 < R y) → (Fintype.card Y : ℝ) ≤ 8 * ∑ y, R y)
    (hδ : 24 * (∑ y, if s y = 1 then (1 : ℝ) else 0) < (Fintype.card Y : ℝ)) :
    ∀ y, R y ≤ 0 := by
  intro y
  by_contra! h
  have hf := hfloor ⟨y,h⟩
  linarith only [hf, hδ, paExcessHits s R hmin hbalance hcap hsmall]

theorem paAtMostTwo {d : ℕ} (S : Finset (Cube d)) (A : Fin d → ℝ)
    (M : Fin d → Fin d → ℝ) (i : Fin d) (hi : 1 - (A i)^2 ≠ 0)
    (h : ∀ x ∈ S, ∀ j, paRow (cubeCoord x i) (cubeCoord x j) (A i) (A j) (M i j) = 0) :
    S.card ≤ 2 := by
  classical
  have inj : Set.InjOn (fun x : Cube d => x i) (S : Set (Cube d)) := by
    intro x hx y hy he
    have hei : cubeCoord x i = cubeCoord y i := by
      change x i = y i at he
      simp [cubeCoord, he]
    funext j
    have hu := h x hx j
    have hv := h y hy j
    unfold paRow at hu hv
    rw [hei] at hu
    have ht : (1-(A i)^2)*(cubeCoord x j - cubeCoord y j) = 0 := by
      linarith only [hu, hv]
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hi)
    cases h₁ : x j <;> cases h₂ : y j <;>
      first | rfl | norm_num [cubeCoord, h₁, h₂] at heq
  calc
    S.card = (S.image (fun x : Cube d => x i)).card :=
      (Finset.card_image_of_injOn inj).symm
    _ ≤ Fintype.card Bool := Finset.card_le_univ _
    _ = 2 := by decide

-- Thus an all-pinned assignment is never a genuine two-hit fiber, even
-- for signed weights. No lower bound on either nonzero weight is needed.
theorem paPairHasAxis {d : ℕ} (a b : Cube d) (hab : a ≠ b) (w : ℝ)
    (hw : w ≠ 0) (hw' : 1-w ≠ 0) :
    ∃ i, 1 - (w*cubeCoord a i + (1-w)*cubeCoord b i)^2 ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  refine ⟨i, ?_⟩
  have hv : 1 - (w*cubeCoord a i + (1-w)*cubeCoord b i)^2 = 4*w*(1-w) := by
    cases ha : a i <;> cases hb : b i <;>
      first | exact (hi (ha.trans hb.symm)).elim | (norm_num [cubeCoord, ha, hb] <;> ring)
  rw [hv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hw'

-- After freezing the affine first moments, charge the original threshold
-- on *all-pinned* assignments directly to the lower-dimensional record.
theorem paPinnedMass {Y : Type*} [Fintype Y] (s : Y → ℕ) (B : Y → Prop)
    [DecidablePred B] (hmin : ∀ y, 1 ≤ s y)
    (hbalance : ∑ y, ((s y : ℝ)-2) = 0) (hB : ∀ y, s y = 2 → ¬B y) :
    (∑ y, if B y then (s y : ℝ) else 0) ≤
      4 * ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  let one (y : Y) : ℝ := if s y = 1 then 1 else 0
  let R (y : Y) : ℝ := (if B y then (s y : ℝ) else 0) - one y
  have cap (y : Y) : R y ≤ (s y : ℝ) := by
    have hn : 0 ≤ one y := by unfold one; split <;> norm_num
    by_cases h : B y
    · simpa [R, h] using sub_le_self (s y : ℝ) hn
    · simp only [R, if_neg h, zero_sub]
      exact (neg_nonpos.mpr hn).trans (Nat.cast_nonneg _)
  have small (y : Y) (hy : s y ≤ 2) : R y ≤ 0 := by
    have h : s y = 1 ∨ s y = 2 := by have := hmin y; omega
    rcases h with h | h
    · by_cases hb : B y <;> norm_num [R, one, h, hb]
    · simp [R, one, hB y h, h]
  have hc := paExcessHits s R hmin hbalance cap small
  simp only [R, Finset.sum_sub_distrib, one] at hc
  linarith only [hc]

theorem paFrozenRecord {k r d ρ δ K W : ℝ} (hk : k ≤ 2*r) (hW : 0 ≤ W)
    (h : Real.sqrt r * W ≤ K*d*(2*ρ*δ)) :
    Real.sqrt k * W ≤ (2*Real.sqrt 2*δ*K) * (d*ρ) := by
  have hs : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt r := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hk
  calc
    _ ≤ (Real.sqrt 2 * Real.sqrt r) * W := mul_le_mul_of_nonneg_right hs hW
    _ = Real.sqrt 2 * (Real.sqrt r * W) := mul_assoc _ _ _
    _ ≤ Real.sqrt 2 * (K*d*(2*ρ*δ)) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring
```
