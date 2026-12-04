```lean
namespace SparsePeel

universe u v

def HalfCovers (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r →
    ∃ C : Finset X, C.card ≤ b ∧
      ∀ y : X, dist y x < r → ∃ c ∈ C, dist y c < r / 2

def ScalarChart (X : Type*) [PseudoMetricSpace X] (m : ℕ) (C : ℝ) : Prop :=
  ∃ G : Fin m → X → ℝ,
    (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ C * |G i x - G i y|

noncomputable def live {I : Type*} [Fintype I] (v : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_live {I : Type*} [Fintype I] {v : I → ℝ} {i : I} :
    i ∈ live v ↔ v i ≠ 0 := by
  classical
  simp [live]

theorem chart_join {X : Type*} [PseudoMetricSpace X] {m n : ℕ} {C : ℝ}
    (A : Fin m → X → ℝ) (B : Fin n → X → ℝ)
    (hA : ∀ i x y, |A i x - A i y| ≤ dist x y)
    (hB : ∀ i x y, |B i x - B i y| ≤ dist x y)
    (detect : ∀ x y, (∃ i, dist x y ≤ C * |A i x - A i y|) ∨
      ∃ j, dist x y ≤ C * |B j x - B j y|) :
    ScalarChart X (m+n) C := by
  let G : Fin (m+n) → X → ℝ := Fin.addCases A B
  refine ⟨G, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [G] using hA j
    · intro j
      simpa [G] using hB j
  · intro x y
    rcases detect x y with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Fin.castAdd n i, by simpa [G] using hi⟩
    · exact ⟨Fin.natAdd m j, by simpa [G] using hj⟩

theorem chart_head_succ {H : Type*} [PseudoMetricSpace H] {a : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (chart : ScalarChart H a C) :
    ScalarChart (H × ℝ) (a+1) C := by
  obtain ⟨G, hG, hlow⟩ := chart
  apply chart_join (fun i (x : H × ℝ) => G i x.1) (fun (_ : Fin 1) x => x.2)
  · intro i x y
    exact (hG i x.1 y.1).trans (le_max_left ..)
  · intro i x y
    rw [← Real.dist_eq]
    exact le_max_right ..
  · intro x y
    rcases le_total (dist x.2 y.2) (dist x.1 y.1) with H | H
    · left
      simpa only [Prod.dist_eq, max_eq_left H] using hlow x.1 y.1
    · right
      refine ⟨0, ?_⟩
      rw [Prod.dist_eq, max_eq_right H, Real.dist_eq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (abs_nonneg (x.2-y.2))

def peelDim : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | s+1, b, a => peelDim s (b^7 * b^7) (a+1) + (b^14+1)

def RepairAt.{w} : Prop :=
  ∀ {X Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype X]
    {b : ℕ}, HalfCovers X b → ∀ (p : X → Y) (t : X → ℝ),
    Function.Surjective p →
    (∀ x y, t x ≤ t y + dist x y) →
    (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) →
    (∀ x y, t x ≤ t y + dist (p x) (p y)) →
    (∀ x y, dist x y < t x → dist x y ≤ 2 * dist (p x) (p y)) →
    (∀ x y, dist x y ≤ 2 * (dist (p x) (p y) + max (t x) (t y))) →
    HalfCovers Y (b^7 * b^7) ∧
      ∀ (m : ℕ) (C : ℝ), 1 ≤ C → ScalarChart Y m C →
        ScalarChart X (m+(b^14+1)) (16*C)

def StepModels (I : Type v) [Fintype I] : Prop :=
  ∀ (H : Type u) [PseudoMetricSpace H] (T : Finset (H × (I → ℝ))) (s : ℕ),
    (∀ x : T, (live x.val.2).card ≤ s+1) →
    ∃ Y : Finset ((H × ℝ) × (I → ℝ)), ∃ p : T → Y, ∃ t : T → ℝ,
      Function.Surjective p ∧ (∀ z : Y, (live z.val.2).card ≤ s) ∧
      (∀ x y, t x ≤ t y + dist x y) ∧
      (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) ∧
      (∀ x y, t x ≤ t y + dist (p x) (p y)) ∧
      (∀ x y, dist x y < t x → dist x y ≤ 2 * dist (p x) (p y)) ∧
      ∀ x y, dist x y ≤ 2 * (dist (p x) (p y) + max (t x) (t y))

theorem sparse_induction {I : Type v} [Fintype I]
    (model : ∀ (H : Type u) [PseudoMetricSpace H]
        (T : Finset (H × (I → ℝ))) (s : ℕ),
      (∀ x : T, (live x.val.2).card ≤ s+1) →
      ∃ Y : Finset ((H × ℝ) × (I → ℝ)), ∃ p : T → Y, ∃ t : T → ℝ,
        Function.Surjective p ∧ (∀ z : Y, (live z.val.2).card ≤ s) ∧
        (∀ x y, t x ≤ t y + dist x y) ∧
        (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) ∧
        (∀ x y, t x ≤ t y + dist (p x) (p y)) ∧
        (∀ x y, dist x y < t x → dist x y ≤ 2 * dist (p x) (p y)) ∧
        ∀ x y, dist x y ≤ 2 * (dist (p x) (p y) + max (t x) (t y)))
    (repair : RepairAt.{max u v}) (s : ℕ) :
    ∀ (H : Type u) [PseudoMetricSpace H] (T : Finset (H × (I → ℝ))) (b a : ℕ),
      HalfCovers T b → (∀ x : T, (live x.val.2).card ≤ s) → ScalarChart H a 1 →
      ScalarChart T (peelDim s b a) ((16:ℝ)^s) := by
  classical
  induction s with
  | zero =>
    intro H _ T b a _ hs chart
    have zeroTail (x : T) : x.val.2 = 0 := by
      funext i
      change x.val.2 i = 0
      by_contra hn
      have pos := Finset.card_pos.mpr (show (live x.val.2).Nonempty from ⟨i, mem_live.mpr hn⟩)
      exact (not_lt_of_ge (hs x)) pos
    have same (x y : T) : dist x y = dist x.val.1 y.val.1 := by
      change max (dist x.val.1 y.val.1) (dist x.val.2 y.val.2) = _
      rw [zeroTail x, zeroTail y, dist_self, max_eq_left dist_nonneg]
    obtain ⟨G, lip, det⟩ := chart
    simp only [peelDim, pow_zero]
    refine ⟨fun i x => G i x.val.1, ?_, ?_⟩
    · intro i x y
      rw [same]
      exact lip i _ _
    · intro x y
      rw [same]
      exact det _ _
  | succ s ih =>
    intro H _ T b a hb hs head
    obtain ⟨Y, p, t, onto, sparseY, shift, lip, height, recov, coarse⟩ :=
      model H T s hs
    obtain ⟨doublingY, lift⟩ := repair hb p t onto shift lip height recov coarse
    have base := ih (H × ℝ) Y (b^7*b^7) (a+1) doublingY sparseY
      (chart_head_succ (by norm_num) head)
    have one : ∀ n : ℕ, (1 : ℝ) ≤ 16^n := by
      intro n
      induction n with
      | zero => simp
      | succ n h => rw [pow_succ]; linarith
    simpa only [peelDim, pow_succ'] using lift _ _ (one s) base

end SparsePeel
```
