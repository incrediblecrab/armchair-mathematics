```lean
namespace MarkedLaw

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def states (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

open Classical in
noncomputable def off (G : SimpleGraph V) (v : V) (s : Finset V) : Finset V :=
  s.filter fun x => x ≠ v ∧ ¬ G.Adj v x

open Classical in
noncomputable def load (G : SimpleGraph V) (v : V) (s : Finset V) : ℕ :=
  (s.filter fun x => G.Adj v x).card

theorem mem_states (G : SimpleGraph V) (s : Finset V) :
    s ∈ states G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  classical
  simp [states]

omit [Fintype V] in
theorem mem_off (G : SimpleGraph V) (v x : V) (s : Finset V) :
    x ∈ off G v s ↔ x ∈ s ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  simp [off]

theorem projection_count (G : SimpleGraph V) (v : V) :
    ((states G).image (off G v)).card =
      ((states G).filter fun s => v ∈ s).card := by
  classical
  have hoff {a : Finset V} (ha : a ∈ (states G).image (off G v)) : v ∉ a := by
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    intro hv
    exact ((mem_off G v v s).mp hv).2.1 rfl
  apply Finset.card_bij (fun a _ => insert v a)
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨(mem_states G _).mpr ?_, by simp⟩
    intro x hx y hy
    rcases mem_insert.mp hx with ex | hx <;>
      rcases mem_insert.mp hy with ey | hy
    · simp [ex, ey]
    · rw [ex]
      exact ((mem_off G v y s).mp hy).2.2
    · rw [ey]
      exact fun h => ((mem_off G v x s).mp hx).2.2 h.symm
    · exact (mem_states G s).mp hs x ((mem_off G v x s).mp hx).1
        y ((mem_off G v y s).mp hy).1
  · intro a ha b hb heq
    have h := congrArg (fun s : Finset V => s.erase v) heq
    simpa [hoff ha, hoff hb] using h
  · intro s hs
    obtain ⟨hs, hv⟩ := mem_filter.mp hs
    refine ⟨off G v s, mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    ext x
    rw [mem_insert, mem_off]
    constructor
    · rintro (rfl | h)
      · exact hv
      · exact h.1
    · intro hx
      by_cases he : x = v
      · exact Or.inl he
      · exact Or.inr ⟨hx, he, (mem_states G s).mp hs v hv x hx⟩

theorem projection_volume (G : SimpleGraph V) :
    ∑ v : V, ((states G).image (off G v)).card =
      ∑ s ∈ states G, s.card := by
  classical
  simp_rw [projection_count]
  calc
    _ = ∑ v : V, ∑ s ∈ states G, if v ∈ s then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ s ∈ states G, ∑ v : V, if v ∈ s then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp

open Classical in
theorem total_load (G : SimpleGraph V) (s : Finset V) :
    ∑ v : V, load G v s = ∑ x ∈ s, (univ.filter fun v => G.Adj v x).card := by
  classical
  calc
    _ = ∑ v : V, ∑ x ∈ s, if G.Adj v x then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [load]
    _ = ∑ x ∈ s, ∑ v : V, if G.Adj v x then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp

open Classical in
theorem load_tail_volume (G : SimpleGraph V) (D t : ℕ)
    (hD : ∀ x : V, (univ.filter fun v => G.Adj v x).card ≤ D) :
    (t+1) * (∑ v : V, ((states G).filter fun s => t < load G v s).card) ≤
      D * ∑ s ∈ states G, s.card := by
  classical
  have ht (v : V) :
      (t+1) * ((states G).filter fun s => t < load G v s).card ≤
        ∑ s ∈ states G, load G v s := by
    let b := (states G).filter fun s => t < load G v s
    calc
      _ = ∑ _s ∈ b, (t+1) := by simp [b, Nat.mul_comm]
      _ ≤ ∑ s ∈ b, load G v s := Finset.sum_le_sum fun s hs =>
        Nat.succ_le_of_lt (mem_filter.mp hs).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v : V, ∑ s ∈ states G, load G v s := sum_le_sum fun v _ => ht v
    _ = ∑ s ∈ states G, ∑ v : V, load G v s := Finset.sum_comm
    _ ≤ ∑ s ∈ states G, D * s.card := by
      apply sum_le_sum
      intro s _
      rw [total_load]
      calc
        _ ≤ ∑ _x ∈ s, D := sum_le_sum fun x _ => hD x
        _ = _ := by simp [Nat.mul_comm]
    _ = _ := (Finset.mul_sum ..).symm

end MarkedLaw
```
