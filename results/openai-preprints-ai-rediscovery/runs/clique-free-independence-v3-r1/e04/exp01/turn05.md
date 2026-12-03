```lean
namespace EdgeMark

theorem no_page_edge {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hf : G.CliqueFree 4) {u v x y : V} (huv : G.Adj u v)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hyu : G.Adj y u) (hyv : G.Adj y v) :
    ¬ G.Adj x y := by
  intro hxy
  have hc : G.IsClique (↑({x,y,u,v} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
  have hn : ({x,y,u,v} : Finset V).card = 4 := by
    simp [hxy.ne, hxu.ne, hxv.ne, hyu.ne, hyv.ne, huv.ne]
  exact hf _ ⟨hc, hn⟩

noncomputable def book {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) : Finset V := by
  classical
  exact insert u (insert v (Finset.univ.filter (fun y => G.Adj y u ∧ G.Adj y v)))

theorem unblocked_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : G.CliqueFree 4)
    {u v x : V} (huv : G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v)
    (I : Finset V) :
    (∀ y ∈ I \ book G u v, ¬ G.Adj x y) ↔ I.filter (G.Adj x) ⊆ {u,v} := by
  classical
  constructor
  · intro h y hy
    obtain ⟨hyI, hxy⟩ := Finset.mem_filter.mp hy
    by_contra hn
    have hnb : y ∉ book G u v := by
      intro hb
      simp only [book, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with rfl | rfl | ⟨hyu, hyv⟩
      · simp at hn
      · simp at hn
      · exact no_page_edge G hf huv hxu hxv hyu hyv hxy
    exact h y (Finset.mem_sdiff.mpr ⟨hyI, hnb⟩) hxy
  · intro h y hy hxy
    obtain ⟨hyI, hn⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_insert.mp (h (Finset.mem_filter.mpr ⟨hyI, hxy⟩)) with rfl | hy'
    · exact hn (by simp [book])
    · obtain rfl := Finset.mem_singleton.mp hy'
      exact hn (by simp [book])

noncomputable def fraction {A : Type} (F : Finset A) (Q : A → Prop) : ℚ := by
  classical
  exact ((F.filter Q).card : ℚ) / F.card

theorem fraction_congr {A : Type} (F : Finset A) {Q R : A → Prop}
    (h : ∀ e ∈ F, Q e ↔ R e) : fraction F Q = fraction F R := by
  classical
  exact congrArg (fun U : Finset A => (U.card : ℚ) / F.card) (Finset.filter_congr h)

theorem flag_law {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : G.CliqueFree 4)
    (x : V) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (F : Finset (V × V)) (hne : F.Nonempty)
    (hF : ∀ e ∈ F, G.Adj e.1 e.2 ∧ G.Adj x e.1 ∧ G.Adj x e.2) :
    let B := I.filter (G.Adj x)
    fraction F (fun e => ∀ y ∈ I \ book G e.1 e.2, ¬ G.Adj x y) =
      (if B = ∅ then 1 else 0) +
        ∑ y ∈ B, if B = {y} then fraction F (fun e => y = e.1 ∨ y = e.2) else 0 := by
  classical
  let B := I.filter (G.Adj x)
  change _ = (if B = ∅ then 1 else 0) +
    ∑ y ∈ B, if B = {y} then fraction F (fun e => y = e.1 ∨ y = e.2) else 0
  calc
    _ = fraction F (fun e => B ⊆ {e.1,e.2}) := by
      apply fraction_congr
      intro e he
      obtain ⟨ha,hb,hc⟩ := hF e he
      exact unblocked_iff G hf ha hb hc I
    _ = _ := by
      by_cases h0 : B = ∅
      · have hn : (F.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
        simp [h0, fraction, hn]
      by_cases hs : ∃ y, B = {y}
      · obtain ⟨y, hy⟩ := hs
        simp [hy, Finset.singleton_subset_iff]
      have hall : ∀ y, B ≠ {y} := fun y hy => hs ⟨y, hy⟩
      simp only [if_neg h0, if_neg (hall _), Finset.sum_const_zero, add_zero]
      calc
        _ = fraction F (fun _ => False) := by
          apply fraction_congr
          intro e heF
          refine ⟨fun hsub => ?_, False.elim⟩
          have hboth : ¬ (e.1 ∈ B ∧ e.2 ∈ B) := fun h =>
            hI _ (Finset.mem_filter.mp h.1).1 _ (Finset.mem_filter.mp h.2).1 (hF e heF).1
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          apply hall y
          refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hy)
          intro z hz
          have h1 := hsub hy
          have h2 := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
          grind
        _ = 0 := by simp [fraction]

end EdgeMark
```
