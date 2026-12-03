import GanTanHuang.General
import GanTanHuang.K78

/-!
# Conjecture 1.7 of Gan, Tan and Huang (arXiv:2611.22824v1) holds for k = 1, 2 and 3

The statement is `Conjecture17At` from `General.lean`, unchanged.

* k = 1: n > d ≥ 1, so n ≥ 2, and a path between two distinct vertices of a connected graph has
  length at least 1; its first edge is a P₂.
* k = 2: n > d ≥ 2, so n ≥ 3. Among the vertices 0, 1, 2, either some path between two of them
  has length at least 2, and its first two edges are a P₃, or 0 is adjacent to both 1 and 2, and
  1, 0, 2 is a P₃.
* k = 3: ⌊(3−3)/4⌋ = 0, so the threshold is exactly 2 (`bound_m0`), and the hypothesis gives two
  distinct vertices u, v of degree at least d ≥ 3. Take a path from u to v. If it has length at
  least 3, its first three edges are a P₄. If it has length 2 or 1, it can be lengthened at one end
  or at both by a neighbour off the path, because u and v have at least 3 neighbours each.

For k = 1, 2 the threshold is never used, so the sign of its denominator (m = ⌊(k−3)/4⌋ = −1 and
d² − d + m = −1 at k = d = 1) does not matter: the conclusion holds for every connected graph with
n > d ≥ k. Together with `not_conjecture17At_ge4` this gives `conjecture17At_iff`: for positive k,
Conjecture 1.7 holds exactly when k ≤ 3.
-/

open SimpleGraph Finset

namespace GanTanHuang17

section Paths

variable {V : Type*} {G : SimpleGraph V}

/-- A path of length at least `j` has an initial segment that is a path of length exactly `j`. -/
theorem exists_path_length_of_le :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → ∀ j, j ≤ p.length →
      ∃ (w : V) (q : G.Walk u w), q.IsPath ∧ q.length = j ∧ q.support ⊆ p.support
  | _, _, .nil, _, j, hj => ⟨_, .nil, Walk.IsPath.nil, by simp at hj; simp [hj], by simp⟩
  | _, _, .cons h p, hp, 0, _ => ⟨_, .nil, Walk.IsPath.nil, rfl, by simp⟩
  | _, _, .cons h p, hp, j + 1, hj => by
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨w, q, hq, hql, hqs⟩ :=
      exists_path_length_of_le p hp.1 j (by simp [Walk.length_cons] at hj; omega)
    refine ⟨w, .cons h q, ?_, by simp [hql], ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨hq, fun hu => hp.2 (hqs hu)⟩
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (hqs hx)

/-- A path of length at least `j` gives some path of length exactly `j`. -/
theorem exists_path_of_le {u v : V} (p : G.Walk u v) (hp : p.IsPath) (j : ℕ) (hj : j ≤ p.length) :
    ∃ (x y : V) (q : G.Walk x y), q.IsPath ∧ q.length = j := by
  obtain ⟨w, q, hq, hql, -⟩ := exists_path_length_of_le p hp j hj
  exact ⟨u, w, q, hq, hql⟩

end Paths

section Fin

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A vertex with more neighbours than `s` has elements has a neighbour outside `s`. -/
theorem exists_adj_not_mem [DecidableRel G.Adj] (v : Fin n) (s : Finset (Fin n))
    (hs : s.card < G.degree v) : ∃ w, G.Adj v w ∧ w ∉ s := by
  by_contra hcon
  have hsub : G.neighborFinset v ⊆ s := by
    intro w hw
    rw [mem_neighborFinset] at hw
    by_contra hws
    exact hcon ⟨w, hw, hws⟩
  have := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at this
  omega

/-- A path from `u` shorter than the degree of `u` extends at `u` to a path one edge longer. -/
theorem extend_path [DecidableRel G.Adj] {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath) (hdeg : p.length < G.degree u) :
    ∃ (x : Fin n) (q : G.Walk x v), q.IsPath ∧ q.length = p.length + 1 := by
  have hmem : u ∈ p.support.toFinset := List.mem_toFinset.2 p.start_mem_support
  have hcard : (p.support.toFinset.erase u).card < G.degree u := by
    rw [Finset.card_erase_of_mem hmem]
    have h1 := List.toFinset_card_le p.support
    rw [Walk.length_support] at h1
    omega
  obtain ⟨w, hw, hws⟩ := exists_adj_not_mem u _ hcard
  have hws' : w ∉ p.support := fun h =>
    hws (Finset.mem_erase.2 ⟨hw.ne.symm, List.mem_toFinset.2 h⟩)
  refine ⟨w, .cons hw.symm p, ?_, by simp⟩
  rw [Walk.cons_isPath_iff]
  exact ⟨hp, hws'⟩

/-- A connected graph on at least 2 vertices has a path of length 1. -/
theorem path1 (hG : G.Connected) (hn : 2 ≤ n) :
    ∃ (x y : Fin n) (p : G.Walk x y), p.IsPath ∧ p.length = 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  obtain ⟨p, hp⟩ := (hG.preconnected a b).exists_isPath
  have hlen : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) hab
    · exact h
  exact exists_path_of_le p hp 1 hlen

/-- A connected graph on at least 3 vertices has a path of length 2. -/
theorem path2 (hG : G.Connected) (hn : 3 ≤ n) :
    ∃ (x y : Fin n) (p : G.Walk x y), p.IsPath ∧ p.length = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  obtain ⟨p, hp⟩ := (hG.preconnected a b).exists_isPath
  obtain ⟨q, hq⟩ := (hG.preconnected a c).exists_isPath
  by_cases hp2 : 2 ≤ p.length
  · exact exists_path_of_le p hp 2 hp2
  by_cases hq2 : 2 ≤ q.length
  · exact exists_path_of_le q hq 2 hq2
  -- both paths are single edges: a ~ b and a ~ c, so b, a, c is a path
  have hp0 : p.length ≠ 0 := fun h => hab (Walk.eq_of_length_eq_zero h)
  have hq0 : q.length ≠ 0 := fun h => hac (Walk.eq_of_length_eq_zero h)
  have hab' : G.Adj a b := Walk.adj_of_length_eq_one (p := p) (by omega)
  have hac' : G.Adj a c := Walk.adj_of_length_eq_one (p := q) (by omega)
  refine ⟨b, c, .cons hab'.symm (.cons hac' .nil), ?_, rfl⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
  · simp [hac]
  · simp [hab.symm, hbc]

/-- Two distinct vertices of degree at least 3 in a connected graph give a path of length 3. -/
theorem path3 [DecidableRel G.Adj] (hG : G.Connected) {u v : Fin n} (huv : u ≠ v) (hu : 3 ≤ G.degree u)
    (hv : 3 ≤ G.degree v) :
    ∃ (x y : Fin n) (p : G.Walk x y), p.IsPath ∧ p.length = 3 := by
  obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_isPath
  have h1 : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) huv
    · exact h
  by_cases h3 : 3 ≤ p.length
  · exact exists_path_of_le p hp 3 h3
  -- p has length 1 or 2: extend at u, then, if needed, at v
  obtain ⟨x, q, hq, hql⟩ := extend_path p hp (by omega)
  by_cases h2 : p.length = 2
  · exact ⟨x, v, q, hq, by omega⟩
  have hp1 : p.length = 1 := by omega
  obtain ⟨y, r, hr, hrl⟩ := extend_path q.reverse hq.reverse (by rw [Walk.length_reverse]; omega)
  rw [Walk.length_reverse] at hrl
  exact ⟨y, x, r, hr, by omega⟩

end Fin

/-- Conjecture 1.7 holds for k = 1. -/
theorem conjecture17At_1 : Conjecture17At 1 := by
  unfold Conjecture17At
  intro n d _ _ _ hkd hdn G _ hG _
  exact path1 hG (by omega)

/-- Conjecture 1.7 holds for k = 2. -/
theorem conjecture17At_2 : Conjecture17At 2 := by
  unfold Conjecture17At
  intro n d _ _ _ hkd hdn G _ hG _
  exact path2 hG (by omega)

/-- Conjecture 1.7 holds for k = 3. -/
theorem conjecture17At_3 : Conjecture17At 3 := by
  unfold Conjecture17At
  intro n d _ _ _ hkd hdn G _ hG hθ
  rw [bound_m0 n d 3 le_rfl (by norm_num)] at hθ
  have h2 : 2 ≤ thetaPlus G d := by exact_mod_cast hθ
  unfold thetaPlus at h2
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.1 (show 1 < (Finset.univ.filter (fun v => d ≤ G.degree v)).card by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact path3 hG huv (by omega) (by omega)

/-- Conjecture 1.7 holds for k = 1, 2, 3. -/
theorem conjecture17At_le3 (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) : Conjecture17At k := by
  interval_cases k
  · exact conjecture17At_1
  · exact conjecture17At_2
  · exact conjecture17At_3

/-- The classification: for positive k, Conjecture 1.7 holds exactly when k ≤ 3. -/
theorem conjecture17At_iff (k : ℕ) (hk : 0 < k) : Conjecture17At k ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra h4
    exact not_conjecture17At_ge4 k (by omega) h
  · exact conjecture17At_le3 k hk

end GanTanHuang17
