```lean
namespace SlabTrace.Portal

inductive Walk {X : Type*} [PseudoMetricSpace X] (a : X) : X → ℝ → Prop
  | start : Walk a a 0
  | step {x y : X} {q : ℝ} : Walk a x q → Walk a y (q + dist x y ^ 2)

theorem walk_cat {X : Type*} [PseudoMetricSpace X] {a b c : X} {p q : ℝ}
    (h : Walk a b p) (g : Walk b c q) : Walk a c (p+q) := by
  induction g with
  | start => simpa using h
  | step _ ih => simpa only [add_assoc] using ih.step

theorem walk_nonneg {X : Type*} [PseudoMetricSpace X] {a b : X} {q : ℝ}
    (h : Walk a b q) : 0 ≤ q := by
  induction h with
  | start => exact le_rfl
  | step _ ih => exact add_nonneg ih (sq_nonneg _)

theorem split_at_time {X : Type*} [PseudoMetricSpace X]
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (T r : ℝ) (hr : 0 < r) {a b : X} {q : ℝ}
    (path : Walk a b q) (ha : t a ≤ T) (hb : T ≤ t b) (hq : q < r^2) :
    ∃ z l u, T ≤ t z ∧ t z < T+r ∧
      Walk a z l ∧ Walk z b u ∧ l+u = q := by
  induction path with
  | start =>
    exact ⟨a, 0, 0, hb, by linarith, .start, .start, by ring⟩
  | @step p y s prev ih =>
    have hs := walk_nonneg prev
    by_cases hp : T ≤ t p
    · obtain ⟨z, l, u, hz, hz', h₁, h₂, eqn⟩ :=
        ih hp (by linarith only [hq, sq_nonneg (dist p y)])
      exact ⟨z, l, u + dist p y ^ 2, hz, hz', h₁, h₂.step, by linarith only [eqn]⟩
    · have hdist : dist p y < r := by
        by_contra! h
        linarith only [hq, hs, pow_le_pow_left₀ hr.le h 2]
      exact ⟨y, s + dist p y ^ 2, 0, hb,
        by linarith only [hp, (abs_le.mp (ht p y)).1, hdist],
        prev.step, .start, add_zero _⟩

theorem vertex_cost {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (v : X → V) (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    {a b : X} {q : ℝ} (path : Walk a b q) :
    dist (v a) (v b)^2 ≤ q := by
  induction path with
  | start => simp
  | @step p y s _ ih =>
    exact (sqtri a p y).trans (add_le_add ih (pow_le_pow_left₀ dist_nonneg (hv p y) 2))

theorem local_walk_table {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hadd : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    (o : V) (T r R ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (n : ℕ) (size : r + 2*(R+r) < (2:ℝ)^n*ε) :
    ∃ C : Finset S, C.card ≤ b^n ∧
      ∀ a d : S, t a ≤ T → T ≤ t d → dist (v a) o ≤ R →
        ∀ q, Walk a d q → q < r^2 →
          ∃ c ∈ C, ∃ l u, Walk a c l ∧ Walk c d u ∧ l+u < q+2*ε^2 := by
  classical
  let strip (z : S) := T ≤ t z ∧ t z < T+r ∧ dist (v z) o ≤ R+r
  have split (a d : S) (ha : t a ≤ T) (hd : T ≤ t d) (ho : dist (v a) o ≤ R)
      (q : ℝ) (p : Walk a d q) (hq : q < r^2) :
      ∃ z l u, strip z ∧ Walk a z l ∧ Walk z d u ∧ l+u = q := by
    obtain ⟨z, l, u, hz, hz', h₁, h₂, eqn⟩ := split_at_time t ht T r hr p ha hd hq
    have H := vertex_cost v hv sqtri h₁
    have near : dist (v a) (v z) < r := by
      by_contra! h
      linarith only [pow_le_pow_left₀ hr.le h 2, H, eqn, hq, walk_nonneg h₂]
    have tri := dist_triangle (v z) (v a) o
    rw [dist_comm (v z) (v a)] at tri
    exact ⟨z, l, u, ⟨hz, hz', by linarith only [tri, near, ho]⟩, h₁, h₂, eqn⟩
  by_cases h : ∃ w, strip w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨C, hC, cover⟩ := partition_doubling_cover S b hb w ε hε n
    refine ⟨C, hC, ?_⟩
    intro a d ha hd ho q p hq
    obtain ⟨z, l, u, hz, h₁, h₂, eqn⟩ := split a d ha hd ho q p hq
    have dt : |t z - t w| ≤ r :=
      abs_le.mpr ⟨by linarith only [hz.1, hw.2.1], by linarith only [hz.2.1, hw.1]⟩
    have tri := dist_triangle (v z) o (v w)
    rw [dist_comm o (v w)] at tri
    obtain ⟨c, hc, hzc⟩ := cover z (by
      linarith only [dt, tri, hw.2.2, hz.2.2, hadd z w, size])
    have back : Walk c z (dist z c ^ 2) := by
      simpa only [zero_add, dist_comm c z] using
        (Walk.step (y := z) (Walk.start (a := c)))
    have hnz : 0 ≤ dist z c := dist_nonneg
    have hsq : dist z c ^ 2 < ε^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hzc) (add_pos_of_nonneg_of_pos hnz hε)]
    exact ⟨c, hc, _, _, h₁.step, walk_cat back h₂, by linarith only [eqn, hsq]⟩
  · refine ⟨∅, by simp, ?_⟩
    intro a d ha hd ho q p hq
    obtain ⟨z, _, _, hz, _⟩ := split a d ha hd ho q p hq
    exact (h ⟨z, hz⟩).elim

theorem matching_cap {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (a d : Fin m → X) (C : Finset X) (B : ℝ)
    (hit : ∀ i, ∃ c ∈ C, ∃ l u, Walk (a i) c l ∧ Walk c (d i) u ∧ l+u < B)
    (miss : ∀ i j, i ≠ j → ∀ q, Walk (a i) (d j) q → B ≤ q) :
    m ≤ C.card := by
  classical
  choose c hc l u hl hu small using hit
  let portal (i : Fin m) : C := ⟨c i, hc i⟩
  have inj : Function.Injective portal := by
    intro i j he
    by_contra hne
    have h : c i = c j := congrArg Subtype.val he
    have p : Walk (a i) (d j) (l i + u j) := walk_cat (h ▸ hl i) (hu j)
    have q : Walk (a j) (d i) (l j + u i) := walk_cat (h.symm ▸ hl j) (hu i)
    linarith only [miss i j hne _ p, miss j i (Ne.symm hne) _ q, small i, small j]
  simpa using Fintype.card_le_of_injective portal inj

-- One table yields a bounded number of rectangles for *all* cheap
-- crossings. The only additional loss is a single quantization step.
theorem crossing_rectangles {X : Type*} [PseudoMetricSpace X]
    (C : Finset X) (H : X → X → Prop) (B δ : ℝ) (M : ℕ)
    (grid : B ≤ (M : ℝ)*δ)
    (hit : ∀ x y, H x y → ∃ c ∈ C, ∃ l u,
      Walk x c l ∧ Walk c y u ∧ l+u < B) :
    ∃ L R : C × Fin M → Set X,
      (∀ x y, H x y → ∃ j, x ∈ L j ∧ y ∈ R j) ∧
      ∀ j x y, x ∈ L j → y ∈ R j → ∃ q, Walk x y q ∧ q < B+δ := by
  have bin (l : ℝ) (hl : 0 ≤ l) (m : ℕ) (hm : l < (m : ℝ)*δ) :
      ∃ j : Fin m, (j.val : ℝ)*δ ≤ l ∧ l < (j.val+1 : ℝ)*δ := by
    induction m with
    | zero => simp at hm; linarith
    | succ m ih =>
      by_cases h : l < (m : ℝ)*δ
      · obtain ⟨j, hj⟩ := ih h
        exact ⟨j.castSucc, hj⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, le_of_not_gt h, by simpa using hm⟩
  let L (j : C × Fin M) := {x : X | ∃ l, Walk x j.1.val l ∧ l < ((j.2.val : ℝ)+1)*δ}
  let R (j : C × Fin M) := {y : X | ∃ u, Walk j.1.val y u ∧ u < B-(j.2.val : ℝ)*δ}
  refine ⟨L, R, ?_, ?_⟩
  · intro x y h
    obtain ⟨c, hc, l, u, hl, hu, small⟩ := hit x y h
    obtain ⟨j, hj, hj'⟩ := bin l (walk_nonneg hl) M (by linarith only [walk_nonneg hu, small, grid])
    exact ⟨(⟨c,hc⟩, j), ⟨l, hl, hj'⟩, ⟨u, hu, by dsimp; linarith only [hj, small]⟩⟩
  · intro j x y hx hy
    obtain ⟨l, hl, h₁⟩ := hx
    obtain ⟨u, hu, h₂⟩ := hy
    exact ⟨l+u, walk_cat hl hu, by linarith only [h₁, h₂]⟩

end SlabTrace.Portal
```
