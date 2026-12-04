```lean
-- Multiply the score by this row relation before applying the support floor.
-- Its degree cost is three, independent of the number of slopes to be frozen.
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

private theorem paDegSub {n : ℕ} (a b : MvPolynomial (Fin n) ℝ) :
    (a-b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  first
  | exact MvPolynomial.totalDegree_sub a b
  | rw [sub_eq_add_neg]
    simpa using MvPolynomial.totalDegree_add a (-b)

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
      (a-b).totalDegree ≤ D := (paDegSub _ _).trans (max_le ha hb)
  apply mulBound _ _ _ _ hp
  unfold paRow
  apply subBound
  · apply mulBound _ _ 2 1
    · rw [pow_two]
      exact subBound _ _ 2 (by simp) (mulBound ai ai 1 1 hai hai)
    · exact subBound _ _ 1 hj haj
  · exact mulBound _ _ 2 1 (subBound _ _ 2 hm (mulBound ai aj 1 1 hai haj))
      (subBound _ _ 1 hi hai)

-- If s has mean two, the total number of hits on s≥3 fibers is at most
-- three times the number of singleton fibers. No penalty for singletons:
-- the annihilator vanishes there too.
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
        simpa [h₁] using h
      by_cases h₂ : s y = 2
      · simpa [h₂] using hsmall y (by omega)
      · have h₃ : 3 ≤ s y := by have := hmin y; omega
        have h₃' : (3 : ℝ) ≤ (s y : ℝ) := by exact_mod_cast h₃
        rw [if_neg h₁]
        linarith [hcap y]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbalance, mul_zero, add_zero]

-- Once all scores times rows vanish everywhere (forced when 24δ<1),
-- a single non-pinned first moment makes the hit set inject into one bit.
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
    cases h₁ : x j <;> cases h₂ : y j <;> simp_all [cubeCoord]
  calc
    S.card = (S.image (fun x : Cube d => x i)).card :=
      (Finset.card_image_of_injOn inj).symm
    _ ≤ Fintype.card Bool := Finset.card_le_univ _
    _ = 2 := by decide
```
