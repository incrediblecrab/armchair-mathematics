```lean
namespace ScoreLaw

open Finset

def fiber {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ) (j : κ) :=
  u.filter fun x => f x = j

private theorem sum_over_fibers {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (a : Finset κ) (f : ι → κ) (w : ι → ℕ)
    (hf : ∀ x ∈ u, f x ∈ a) :
    ∑ j ∈ a, ∑ x ∈ fiber u f j, w x = ∑ x ∈ u, w x := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hf x hx]

def bad {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ)
    (w : ι → ℕ) (D t : ℕ) (j : κ) : Prop :=
  t * (fiber u f j).card < D + ∑ x ∈ fiber u f j, w x

open Classical in
theorem score_tail {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (f : ι → κ) (w : ι → ℕ) (D t : ℕ) :
    t * (u.filter fun x => bad u f w D t (f x)).card ≤
      D * (u.image f).card + ∑ x ∈ u, w x := by
  classical
  let b := u.filter fun x => bad u f w D t (f x)
  have hfb : ∀ x ∈ b, f x ∈ u.image f := fun x hx =>
    mem_image_of_mem _ (mem_filter.mp hx).1
  have hp (j : κ) :
      t * (fiber b f j).card ≤ D + ∑ x ∈ fiber u f j, w x := by
    by_cases h : bad u f w D t j
    · have hsub : fiber b f j ⊆ fiber u f j := by
        intro x hx
        obtain ⟨hb, he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1, he⟩
      exact (Nat.mul_le_mul_left t (card_le_card hsub)).trans (Nat.le_of_lt h)
    · have he : fiber b f j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hb, he⟩ := mem_filter.mp hx
        exact h (he ▸ (mem_filter.mp hb).2)
      simp [he]
  have hcount := sum_over_fibers b (u.image f) f (fun _ => 1) hfb
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hcount
  change t * b.card ≤ _
  rw [← hcount, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ u.image f, (D + ∑ x ∈ fiber u f j, w x) :=
      sum_le_sum fun j _ => hp j
    _ = _ := by
      rw [sum_add_distrib, sum_over_fibers u (u.image f) f w
        (fun x hx => mem_image_of_mem _ hx)]
      simp [Nat.mul_comm]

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

private theorem mem_states (G : SimpleGraph V) (s : Finset V) :
    s ∈ states G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  classical
  simp [states]

omit [Fintype V] in
private theorem mem_off (G : SimpleGraph V) (v x : V) (s : Finset V) :
    x ∈ off G v s ↔ x ∈ s ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  simp [off]

private theorem projection_count (G : SimpleGraph V) (v : V) :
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

private theorem projection_volume (G : SimpleGraph V) :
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
private theorem total_load (G : SimpleGraph V) (s : Finset V) :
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
theorem exposed_score_tail (G : SimpleGraph V) (D t : ℕ)
    (hD : ∀ x : V, (univ.filter fun v => G.Adj v x).card ≤ D) :
    t * (∑ v : V, ((states G).filter fun s =>
      bad (states G) (off G v) (load G v) D t (off G v s)).card) ≤
      2 * D * ∑ s ∈ states G, s.card := by
  classical
  have hload : ∑ v : V, ∑ s ∈ states G, load G v s ≤
      D * ∑ s ∈ states G, s.card := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_le_sum
    intro s _
    rw [total_load]
    calc
      _ ≤ ∑ _x ∈ s, D := sum_le_sum fun x _ => hD x
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v : V, (D * ((states G).image (off G v)).card +
        ∑ s ∈ states G, load G v s) :=
      sum_le_sum fun v _ => score_tail (states G) (off G v) (load G v) D t
    _ = D * (∑ s ∈ states G, s.card) +
        ∑ v : V, ∑ s ∈ states G, load G v s := by
      rw [sum_add_distrib, ← Finset.mul_sum, projection_volume]
    _ ≤ _ := by
      calc
        _ ≤ D * (∑ s ∈ states G, s.card) + D * ∑ s ∈ states G, s.card :=
          Nat.add_le_add_left hload _
        _ = _ := by ring

end ScoreLaw
```
