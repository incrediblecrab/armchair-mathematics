```lean
namespace SparsePeel

universe w

def HalfCovers (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r →
    ∃ C : Finset X, C.card ≤ b ∧
      ∀ y : X, dist y x < r → ∃ c ∈ C, dist y c < r / 2

def ScalarChart (X : Type*) [PseudoMetricSpace X] (m : ℕ) (C : ℝ) : Prop :=
  ∃ G : Fin m → X → ℝ,
    (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ C * |G i x - G i y|

def RepairAt.{v} : Prop :=
  ∀ {X Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype X]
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

private abbrev Det {X : Type*} [PseudoMetricSpace X] (n : ℕ) (h : X → ℝ) :=
  ∃ G : Fin n → X → ℝ, (∀ t x y, |G t x - G t y| ≤ dist x y) ∧
    ∀ x y, 0 < h x / 8 → h x / 8 ≤ h y / 8 →
      8 * (h x / 8) ≤ dist x y → dist x y ≤ 32 * (h x / 8) →
      ∃ t, 2 * (h x / 8) ≤ |G t x - G t y|

section RepairLink

variable
  (cover_pow : ∀ {X : Type w} [PseudoMetricSpace X] {b : ℕ},
    HalfCovers X b → ∀ (x : X) (a : ℝ), 0 < a → ∀ n : ℕ,
    ∃ C : Finset X, C.card ≤ b^n ∧
      ∀ y : X, dist y x < (2:ℝ)^n * a → ∃ c ∈ C, dist y c < a)
  (base_image_doubling : ∀ {X Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {b n : ℕ}, HalfCovers X b → ∀ p : X → Y, Function.Surjective p →
    ∀ (h : X → ℝ) (K : ℝ), 1 ≤ K → 32*K^2 ≤ (2:ℝ)^n →
    (∀ x y, dist (p x) (p y) ≤ K * dist x y) →
    (∀ x y, h x ≤ h y + dist (p x) (p y)) →
    (∀ x y, dist x y < h x → dist x y ≤ K * dist (p x) (p y)) →
    (∀ x y, dist x y ≤ K * (dist (p x) (p y) + max (h x) (h y))) →
    HalfCovers Y (b^n*b^n))
  (collapsed_pair_heights : ∀ {X Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X → Y) (h : X → ℝ) (K : ℝ), 1 ≤ K →
    (∀ x y, h x ≤ h y + dist (p x) (p y)) →
    (∀ x y, dist x y < h x → dist x y ≤ K * dist (p x) (p y)) →
    (∀ x y, dist x y ≤ K * (dist (p x) (p y) + max (h x) (h y))) →
    ∀ x y, 4*K * dist (p x) (p y) < dist x y →
      max (h x) (h y) ≤ dist x y ∧ dist x y < 2*K * min (h x) (h y))
  (peel_detectors : ∀ {X : Type w} [PseudoMetricSpace X] [Fintype X]
    (b : ℕ) (h : X → ℝ), (∀ x y, h x ≤ h y + dist x y) →
    (∀ c : X, ∀ e : ℝ, 0 < e → ∃ C : Finset X, C.card ≤ b^14 ∧
      ∀ z, dist z c < (2:ℝ)^14*e → ∃ u ∈ C, dist z u < e) → Det (b^14+1) h)
  (lift_chart : ∀ {X Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {m n : ℕ} {C : ℝ}, 1 ≤ C → ScalarChart Y m C → ∀ (p : X → Y) (h : X → ℝ),
    (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) →
    (∀ x y, 8 * dist (p x) (p y) < dist x y →
      max (h x) (h y) ≤ dist x y ∧ dist x y < 4 * min (h x) (h y)) →
    Det n h → ScalarChart X (m+n) (16*C))

include cover_pow base_image_doubling collapsed_pair_heights peel_detectors lift_chart in
theorem repair_link : RepairAt.{w} := by
  intro X Y _ _ _ b hb p t onto shift lip height recov coarse
  refine ⟨base_image_doubling (n := 7) hb p onto t 2 (by norm_num) (by norm_num)
    lip height recov coarse, ?_⟩
  intro m C hC hbase
  refine lift_chart hC hbase p t lip ?_
    (peel_detectors b t shift (fun c e he => cover_pow hb c e he 14))
  intro x y hxy
  have cmp := collapsed_pair_heights p t 2 (by norm_num) height recov coarse x y
  norm_num only [show (4:ℝ)*2 = 8 by norm_num, show (2:ℝ)*2 = 4 by norm_num] at cmp
  exact cmp hxy

end RepairLink

noncomputable def live {I : Type*} [Fintype I] (v : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

def peelDim : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | s+1, b, a => peelDim s (b^7 * b^7) (a+1) + (b^14+1)

def sparseDim (s b : ℕ) := peelDim s (b^(4*s+2)) 1

noncomputable def sparseLoss (s : ℕ) : ℝ := (2*(s:ℝ)+1)*16^s

theorem finite_sparse_link
    (core : ∀ (I : Type) [Fintype I] (s : ℕ) (H : Type) [PseudoMetricSpace H]
      (T : Finset (H × (I → ℝ))) (b a : ℕ),
      HalfCovers T b → (∀ x : T, (live x.val.2).card ≤ s) → ScalarChart H a 1 →
      ScalarChart T (peelDim s b a) ((16:ℝ)^s))
    (sparse_finite_model : ∀ {S : Set RealL2} [Fintype S] (s : ℕ),
      (∀ x : S, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) →
      ∃ W : Finset ℕ, ∃ T : Finset (ℝ × (W → ℝ)), ∃ q : S → T,
        Function.Surjective q ∧ (∀ z : T, (live z.val.2).card ≤ s) ∧
        (∀ x y, dist (q x) (q y) ≤ dist x y) ∧
        ∀ x y, dist x y ≤ (2*(s:ℝ)+1) * dist (q x) (q y))
    (sparse_transport_cover : ∀ {Y : Type} [PseudoMetricSpace Y]
      {S : Set RealL2} {b n : ℕ}, DoublingAtMost S b →
      ∀ q : S → Y, Function.Surjective q → ∀ A : ℝ, 0 < A → 2*A ≤ (2:ℝ)^n →
      (∀ x y, dist (q x) (q y) ≤ dist x y) →
      (∀ x y, dist x y ≤ A * dist (q x) (q y)) → HalfCovers Y (b^n))
    {S : Set RealL2} [Fintype S] {b s : ℕ} (hb : DoublingAtMost S b)
    (hs : ∀ x : S, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) :
    ScalarChart S (sparseDim s b) (sparseLoss s) := by
  classical
  obtain ⟨W, T, q, onto, sparseT, upper, lower⟩ := sparse_finite_model s hs
  have powBound (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) n]
  let A := 2*(s:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : 2*A ≤ (2:ℝ)^(4*s+2) := by
    have H := powBound (4*s+2)
    push_cast at H
    dsimp only [A]
    linarith only [H]
  have hT := sparse_transport_cover hb q onto A hA hn upper lower
  have head : ScalarChart ℝ 1 1 := by
    refine ⟨fun _ x => x, ?_, ?_⟩
    · intro _ _ _
      exact le_rfl
    · intro x y
      exact ⟨0, by rw [Real.dist_eq, one_mul]⟩
  obtain ⟨G, lip, det⟩ := core W s ℝ T _ 1 hT sparseT head
  refine ⟨fun i x => G i (q x), fun i x y => (lip i _ _).trans (upper x y), ?_⟩
  intro x y
  obtain ⟨i, hi⟩ := det (q x) (q y)
  refine ⟨i, (lower x y).trans ?_⟩
  simpa only [sparseLoss, mul_assoc, A] using mul_le_mul_of_nonneg_left hi hA.le

end SparsePeel
```
