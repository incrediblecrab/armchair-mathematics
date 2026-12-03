```lean
namespace SparseTests

theorem thin_net {X : Type*} [MetricSpace X] (A : Finset X) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B : Finset X, B ⊆ A ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) ∧
      ∀ x ∈ A, ∃ z ∈ B, dist x z ≤ δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨B, hBA, hsep, hcov⟩ := ih
    by_cases hn : ∃ z ∈ B, dist x z ≤ δ
    · refine ⟨B, fun z hz => Finset.mem_insert_of_mem (hBA hz), hsep, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy
      · simpa only [he] using hn
      · exact hcov y hy
    · have far (z : X) (hz : z ∈ B) : δ ≤ dist x z :=
        (lt_of_not_ge (fun h => hn ⟨z, hz, h⟩)).le
      refine ⟨insert x B, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hz
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert_of_mem (hBA hz)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          rcases Finset.mem_insert.mp hv with he | hv
          · exact (huv he.symm).elim
          · exact far v hv
        · rcases Finset.mem_insert.mp hv with he | hv
          · subst v
            rw [dist_comm]
            exact far u hu
          · exact hsep u hu v hv huv
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · exact ⟨x, Finset.mem_insert_self .., by simpa only [he, dist_self] using hδ⟩
        · obtain ⟨z, hz, hd⟩ := hcov y hy
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩

theorem finite_net_parents (X : Type*) [MetricSpace X] [Fintype X]
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hbase : ∀ x y : X, x ≠ y → r 0 ≤ dist x y) :
    ∃ (net : ℕ → Finset X) (up : ℕ → X → X),
      (∀ x, x ∈ net 0) ∧ Antitone net ∧
      (∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y) ∧
      (∀ i, ∀ x ∈ net i, up i x ∈ net (i+1) ∧ dist x (up i x) ≤ r (i+1)) ∧
      (∀ i, ∀ x ∈ net (i+1), up i x = x) := by
  classical
  let nextNet (i : ℕ) (A : Finset X) := Classical.choose (thin_net A (r (i+1)) (hr _))
  let net : ℕ → Finset X := Nat.rec Finset.univ (fun i A => nextNet i A)
  have spec (i : ℕ) : net (i+1) ⊆ net i ∧
      (∀ x ∈ net (i+1), ∀ y ∈ net (i+1), x ≠ y → r (i+1) ≤ dist x y) ∧
      ∀ x ∈ net i, ∃ z ∈ net (i+1), dist x z ≤ r (i+1) :=
    Classical.choose_spec (thin_net (net i) (r (i+1)) (hr _))
  have parent (i : ℕ) (x : X) : ∃ z : X,
      (x ∈ net i → z ∈ net (i+1) ∧ dist x z ≤ r (i+1)) ∧
      (x ∈ net (i+1) → z = x) := by
    by_cases h : x ∈ net (i+1)
    · exact ⟨x, fun _ => ⟨h, by simpa only [dist_self] using hr (i+1)⟩, fun _ => rfl⟩
    by_cases hx : x ∈ net i
    · obtain ⟨z, hz, hd⟩ := (spec i).2.2 x hx
      exact ⟨z, fun _ => ⟨hz, hd⟩, fun h' => (h h').elim⟩
    · exact ⟨x, fun h' => (hx h').elim, fun _ => rfl⟩
  choose up hop hfix using parent
  refine ⟨net, up, fun x => Finset.mem_univ x,
    antitone_nat_of_succ_le (fun i => (spec i).1), ?_, hop, hfix⟩
  intro i
  cases i with
  | zero => exact fun x _ y _ h => hbase x y h
  | succ i => exact (spec i).2.1

theorem dyadic_bracket (r : ℕ → ℝ) (dbl : ∀ i, r (i+1) = 2*r i) (L d : ℝ)
    (h0 : L*r 0 ≤ d) (m : ℕ) (htop : d < 2*L*r m) :
    ∃ i ≤ m, L*r i ≤ d ∧ d < 2*L*r i := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, htop⟩
  | succ m ih =>
    by_cases hd : d < 2*L*r m
    · obtain ⟨i, hi, hl, hu⟩ := ih hd
      exact ⟨i, hi.trans (Nat.le_succ m), hl, hu⟩
    · refine ⟨m+1, le_rfl, ?_, htop⟩
      rw [dbl m]
      linarith only [le_of_not_gt hd]

theorem finite_scales (X : Type*) [MetricSpace X] [Fintype X] (L : ℝ) (hL : 1 ≤ L) :
    ∃ (r : ℕ → ℝ) (m : ℕ), (∀ i, 0 < r i) ∧ (∀ i, r (i+1) = 2*r i) ∧
      (∀ x y : X, x ≠ y → r 0 ≤ dist x y) ∧
      ∀ x y : X, x ≠ y → ∃ i ≤ m, L*r i ≤ dist x y ∧ dist x y < 2*L*r i := by
  classical
  let A : Finset ℝ := insert 1 (Finset.univ.image (fun p : X × X => dist p.1 p.2))
  let B := A.filter (fun t => 0 < t)
  have hone : (1 : ℝ) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., by norm_num⟩
  have hB : B.Nonempty := ⟨1, hone⟩
  let lo := B.min' hB
  let hi := B.max' hB
  have hlo : 0 < lo := (Finset.mem_filter.mp (B.min'_mem hB)).2
  have hit {x y : X} (h : x ≠ y) : dist x y ∈ B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩), dist_pos.mpr h⟩
  have hL0 : 0 < L := by linarith only [hL]
  let r (i : ℕ) := (2 : ℝ)^i * (lo/L)
  have pos (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have dbl (i : ℕ) : r (i+1) = 2*r i := by dsimp only [r]; rw [pow_succ]; ring
  have val (i : ℕ) : L*r i = (2 : ℝ)^i * lo := by
    dsimp only [r]
    field_simp [ne_of_gt hL0] <;> ring
  have rz : L*r 0 = lo := by simpa only [pow_zero, one_mul] using val 0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (hi/lo) (by norm_num : (1:ℝ) < 2)
  have ht : hi < L*r m := by rw [val]; exact (div_lt_iff₀ hlo).mp hm
  refine ⟨r, m, pos, dbl, ?_, ?_⟩
  · intro x y h
    have hv := mul_le_mul_of_nonneg_right hL (pos 0).le
    have hd : lo ≤ dist x y := B.min'_le _ (hit h)
    linarith only [hv, rz, hd]
  · intro x y h
    refine dyadic_bracket r dbl L (dist x y) ?_ m ?_
    · rw [rz]
      exact B.min'_le _ (hit h)
    · have hd : dist x y ≤ hi := B.le_max' _ (hit h)
      linarith only [hd, ht, mul_pos hL0 (pos m)]

end SparseTests
```
