import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


open Classical

def regDouble {V : Type} (G : SimpleGraph V) (fill : V → Prop) :
    SimpleGraph (Bool × V) where
  Adj a b := (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨
    (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ fill a.2)
  symm := ⟨by
    rintro a b (⟨h, e⟩ | ⟨h, e, f⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨Ne.symm h, e.symm, e ▸ f⟩⟩
  loopless := ⟨by intro a; simp⟩

theorem regDouble_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) (b : Bool) (v : V) :
    (regDouble G fill).degree (b, v) =
      G.degree v + (if fill v then 1 else 0) := by
  classical
  let s := (G.neighborFinset v).map (Function.Embedding.sectR b V)
  have hs (c : Bool) (w : V) : (c, w) ∈ s ↔ b = c ∧ G.Adj v w := by
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := Finset.mem_map.mp h
      change (b, x) = (c, w) at e
      cases e
      exact ⟨rfl, (G.mem_neighborFinset v x).mp hx⟩
    · rintro ⟨rfl, h⟩
      exact Finset.mem_map.mpr ⟨w, (G.mem_neighborFinset v w).mpr h, rfl⟩
  have hn : (!b, v) ∉ s := by rw [hs]; cases b <;> simp
  by_cases hv : fill v
  · have he : (regDouble G fill).neighborFinset (b, v) = insert (!b, v) s := by
      ext ⟨c, w⟩
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hs]
      change (b = c ∧ G.Adj v w ∨ b ≠ c ∧ v = w ∧ fill v) ↔ _
      cases b <;> cases c <;> simp [hv, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_insert_of_notMem hn]
    simp [s, hv, SimpleGraph.card_neighborFinset_eq_degree]
  · have he : (regDouble G fill).neighborFinset (b, v) = s := by
      ext ⟨c, w⟩
      rw [SimpleGraph.mem_neighborFinset, hs]
      change (b = c ∧ G.Adj v w ∨ b ≠ c ∧ v = w ∧ fill v) ↔ _
      simp [hv]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
    simp [s, hv, SimpleGraph.card_neighborFinset_eq_degree]

theorem regDouble_cliqueFree {V : Type} (G : SimpleGraph V) (fill : V → Prop)
    {r : ℕ} (hr : 3 ≤ r) (hg : G.CliqueFree r) : (regDouble G fill).CliqueFree r := by
  classical
  intro s hc
  have cross {x y : Bool × V} (e : (regDouble G fill).Adj x y) (h : x.1 ≠ y.1) :
      x.2 = y.2 := by
    rcases e with e | e
    · exact (h e.1).elim
    · exact e.2.1
  have layer (x : Bool × V) (hx : x ∈ s) (y : Bool × V) (hy : y ∈ s) :
      x.1 = y.1 := by
    by_contra h
    have hxy : x ≠ y := fun e => h (congrArg Prod.fst e)
    have h₂ := cross (hc.isClique hx hy hxy) h
    have hlt : ({x, y} : Finset _).card < s.card := by
      simpa [hxy, hc.card_eq] using (show 2 < r by omega)
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    by_cases hzx : z.1 = x.1
    · have hzy : z.1 ≠ y.1 := fun e => h (hzx.symm.trans e)
      have e := cross (hc.isClique hz hy hz'.2) hzy
      exact hz'.1 (Prod.ext hzx (e.trans h₂.symm))
    · have aux (a b c : Bool) : a ≠ b → c ≠ a → c = b := by
        cases a <;> cases b <;> cases c <;> decide
      have e := cross (hc.isClique hz hx hz'.1) hzx
      exact hz'.2 (Prod.ext (aux _ _ _ h hzx) (e.trans h₂))
  apply hg (s.image Prod.snd)
  constructor
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have e := hc.isClique hx hy (fun eq => hab (congrArg Prod.snd eq))
    rcases e with e | e
    · exact e.2
    · exact (e.1 (layer x hx y hy)).elim
  · rw [Finset.card_image_of_injOn, hc.card_eq]
    intro x hx y hy e
    exact Prod.ext (layer x hx y hy) e

theorem regDouble_card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) (s : Finset (Bool × V)) (hs : (regDouble G fill).IsIndepSet ↑s) :
    s.card ≤ 2 * G.indepNum := by
  classical
  let slice (b : Bool) := s.filter (fun x => x.1 = b)
  have hslice (b : Bool) : (slice b).card ≤ G.indepNum := by
    let u := (slice b).image Prod.snd
    have hi : G.IsIndepSet ↑u := by
      intro a ha c hc hne hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyb⟩ := Finset.mem_filter.mp hy
      exact hs hxs hys (fun e => hne (congrArg Prod.snd e))
        (Or.inl ⟨hxb.trans hyb.symm, hadj⟩)
    have hinj : Set.InjOn Prod.snd ↑(slice b) := by
      intro x hx y hy e
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) e
    simpa [u, Finset.card_image_of_injOn hinj] using hi.card_le_indepNum
  have hsplit : s = slice false ∪ slice true := by
    ext x
    cases h : x.1 <;> simp [slice, h]
  calc
    s.card = (slice false ∪ slice true).card := congrArg Finset.card hsplit
    _ ≤ (slice false).card + (slice true).card := by apply Finset.card_union_le
    _ ≤ 2 * G.indepNum := by have := hslice false; have := hslice true; omega

theorem regDouble_indepNum {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) : (regDouble G fill).indepNum ≤ 2 * G.indepNum := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, (regDouble G fill).IsNIndepSet (regDouble G fill).indepNum t := by
    exact?
  rw [← ht.card_eq]
  exact regDouble_card_le G fill t ht.isIndepSet

#check SimpleGraph.IsRegularOfDegree
#check SimpleGraph.sum_degrees_eq_twice_card_edges
#check SimpleGraph.CliqueFree.mono
#check SimpleGraph.CliqueFree.induce
#check SimpleGraph.degree_induce_le
#check SimpleGraph.indepNum_induce_le
#check Nat.floor_le
#check Nat.lt_floor_add_one



end Problem
