```lean
namespace FiberDescent

private theorem sum_by_fiber {I W : Type} [Fintype I] [DecidableEq I]
    (p : W → I) (s : Finset W) (μ : W → ℕ) (x : I → ℕ) :
    (∑ j, (s.filter (fun b => p b = j)).sum μ * x j) =
      s.sum (fun b => μ b * x (p b)) := by
  classical
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp [ite_mul]

private theorem covered_sum {W : Type} [Fintype W] [DecidableEq W]
    (r : W → W → Prop) (a : W) (w : W → ℕ) :
    (firstNeighbors r a ∪ secondNeighbors r a).sum w =
      (firstNeighbors r a).sum w + (secondNeighbors r a).sum w := by
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro b hf hs
  simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ,
    true_and] at hf hs
  exact hs.2.1 hf

private theorem strict_level {I : Type} [Fintype I] (d t x : I → ℕ)
    (h : (∑ j, t j * x j) < 2 * ∑ j, d j * x j) :
    ∃ n : ℕ, (∑ j, if n < t j then x j else 0) <
      2 * ∑ j, if n < d j then x j else 0 := by
  classical
  let B := ∑ j, (d j + t j)
  have bound (j : I) : d j + t j ≤ B :=
    Finset.single_le_sum (f := fun k => d k + t k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have layers (f : I → ℕ) (hf : ∀ j, f j ≤ B) :
      (∑ n ∈ Finset.range B, ∑ j, if n < f j then x j else 0) =
        ∑ j, f j * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have eqr : (Finset.range B).filter (fun n => n < f j) = Finset.range (f j) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hf j
      omega
    simp [← Finset.sum_filter, eqr, nsmul_eq_mul]
  by_contra! hn
  have hh := Finset.sum_le_sum (s := Finset.range B) (fun n _ => hn n)
  rw [← Finset.mul_sum, layers d (fun j => by have := bound j; omega),
    layers t (fun j => by have := bound j; omega)] at hh
  exact h.not_ge hh

/-- If every spanning subrelation of the base has a good vertex at weights `x`,
a lift satisfying weighted Hall expansion along each base arc has an entire good
fiber at weights `μ b * x (p b)`. For `μ = 1`, a matching saturating the source
fiber of each base arc suffices; the matchings need not be compatible. -/
theorem good_fiber_of_spanning_subrelations
    {I W : Type} [Fintype I] [Fintype W]
    (q : I → I → Prop) (r : W → W → Prop) (p : W → I)
    (hq : IsOriented q) (proj : ∀ {a b}, r a b → q (p a) (p b))
    (μ : W → ℕ) (x : I → ℕ)
    (expand : ∀ i j, q i j → ∀ S T : Finset W,
      (∀ a ∈ S, p a = i) →
      (∀ a ∈ S, ∀ b, r a b → p b = j → b ∈ T) →
      S.sum μ ≤ T.sum μ)
    (base : ∀ s : I → I → Prop, (∀ i j, s i j → q i j) →
      ∃ i, (firstNeighbors s i).sum x ≤ (secondNeighbors s i).sum x) :
    ∃ i, ∀ a, p a = i →
      (firstNeighbors r a).sum (fun b => μ b * x (p b)) ≤
      (secondNeighbors r a).sum (fun b => μ b * x (p b)) := by
  classical
  by_contra! hno
  choose a ha hbad using hno
  let F (i : I) := firstNeighbors r (a i)
  let C (i : I) := F i ∪ secondNeighbors r (a i)
  let slice (S : Finset W) (j : I) := S.filter (fun b => p b = j)
  let d (i j : I) := (slice (F i) j).sum μ
  let t (i j : I) := (slice (C i) j).sum μ
  have direct (i j : I) : d i j ≤ t i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro b hb
    obtain ⟨hf, hj⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hf, hj⟩
  have support {i j : I} (hd : 0 < d i j) : q i j := by
    by_contra hn
    have he : slice (F i) j = ∅ := by
      ext b
      constructor
      · intro hb
        obtain ⟨hf, hj⟩ := Finset.mem_filter.mp hb
        have hr : r (a i) b := by simpa [F, firstNeighbors] using hf
        exact (hn (by simpa only [ha i, hj] using proj hr)).elim
      · simp
    simp [d, he] at hd
  have step (i k j : I) (hkj : q k j) : d i k ≤ t i j := by
    apply expand k j hkj (slice (F i) k) (slice (C i) j)
    · exact fun b hb => (Finset.mem_filter.mp hb).2
    · intro b hb c hbc hc
      have hab : r (a i) b := by
        simpa [F, firstNeighbors] using (Finset.mem_filter.mp hb).1
      refine Finset.mem_filter.mpr ⟨?_, hc⟩
      by_cases hac : r (a i) c
      · exact Finset.mem_union_left _ (by simpa [F, firstNeighbors] using hac)
      · have hne : c ≠ a i := by
          rintro rfl
          exact hq.asymmetric (proj hab) (proj hbc)
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hne, hac, b, hab, hbc⟩
  have gap (i : I) : (∑ j, t i j * x j) < 2 * ∑ j, d i j * x j := by
    dsimp only [t, d, slice]
    rw [sum_by_fiber, sum_by_fiber]
    dsimp only [C, F]
    rw [covered_sum]
    have := hbad i
    omega
  choose n hn using fun i => strict_level (d i) (t i) x (gap i)
  let s (i j : I) : Prop := n i < d i j
  have hs (i j : I) (h : s i j) : q i j :=
    support ((Nat.zero_le (n i)).trans_lt h)
  obtain ⟨i, hi⟩ := base s hs
  have hf : (firstNeighbors s i).sum x =
      ∑ j, if n i < d i j then x j else 0 := by
    simp only [firstNeighbors, s, Finset.sum_filter]
  have hsub : firstNeighbors s i ∪ secondNeighbors s i ⊆
      Finset.univ.filter (fun j => n i < t i j) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with h | h
    · have he : n i < d i j := by simpa [firstNeighbors, s] using h
      exact he.trans_le (direct i j)
    · have hp : ∃ k, s i k ∧ s k j := (Finset.mem_filter.mp h).2.2.2
      obtain ⟨k, hik, hkj⟩ := hp
      exact (show n i < d i k from hik).trans_le (step i k j (hs k j hkj))
  have hc := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [covered_sum, Finset.sum_filter] at hc
  have hh := hn i
  rw [← hf] at hh
  omega

end FiberDescent
```
