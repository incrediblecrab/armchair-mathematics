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

theorem mem_states (G : SimpleGraph V) (s : Finset V) :
    s ∈ states G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  classical
  simp [states]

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
    rcases mem_insert.mp hx with rfl | hx <;>
      rcases mem_insert.mp hy with rfl | hy
    · simp
    · exact ((mem_off G v y s).mp hy).2.2
    · exact fun h => ((mem_off G v x s).mp hx).2.2 h.symm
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

end MarkedLaw
```
