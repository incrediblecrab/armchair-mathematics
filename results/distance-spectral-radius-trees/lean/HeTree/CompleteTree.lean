import HeTree.Order

/-! # The complete Δ-ary tree in breadth-first labels -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace HeTree

/-- The parent label is smaller than the label. -/
theorem ct_par_lt {Δ j : ℕ} (hj : j ≠ 0) : (j - 2) / (Δ - 1) < j := by
  have h1 := Nat.div_le_self (j - 2) (Δ - 1)
  generalize (j - 2) / (Δ - 1) = q at h1 ⊢
  omega

/-- The complete Δ-ary tree on `n` vertices, labelled breadth-first: vertex 0 is the root and the
parent of `j ≥ 1` is `(j - 2) / (Δ - 1)` (natural-number subtraction and division). So the root
has children 1..Δ and vertex i ≥ 1 has children Δ+(i-1)(Δ-1)+1 .. Δ+i(Δ-1), truncated at n-1. -/
def completeTree (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj a b := (a.val ≠ 0 ∧ b.val = (a.val - 2) / (Δ - 1)) ∨ (b.val ≠ 0 ∧ a.val = (b.val - 2) / (Δ - 1))
  symm := by
    have key : ∀ a b : Fin n,
        ((a.val ≠ 0 ∧ b.val = (a.val - 2) / (Δ - 1)) ∨ (b.val ≠ 0 ∧ a.val = (b.val - 2) / (Δ - 1))) →
        ((b.val ≠ 0 ∧ a.val = (b.val - 2) / (Δ - 1)) ∨ (a.val ≠ 0 ∧ b.val = (a.val - 2) / (Δ - 1))) :=
      fun a b h => h.symm
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    have key : ∀ a : Fin n,
        ¬ ((a.val ≠ 0 ∧ a.val = (a.val - 2) / (Δ - 1)) ∨ (a.val ≠ 0 ∧ a.val = (a.val - 2) / (Δ - 1))) := by
      intro a h
      have h2 : a.val ≠ 0 ∧ a.val = (a.val - 2) / (Δ - 1) := by
        rcases h with h | h <;> exact h
      have h3 := ct_par_lt (Δ := Δ) h2.1
      have h4 := h2.2
      generalize (a.val - 2) / (Δ - 1) = q at h3 h4
      omega
    first
      | exact ⟨key⟩
      | exact key

theorem completeTree_adj {n Δ : ℕ} {a b : Fin n} : (completeTree n Δ).Adj a b ↔ (a.val ≠ 0 ∧ b.val = (a.val - 2) / (Δ - 1)) ∨ (b.val ≠ 0 ∧ a.val = (b.val - 2) / (Δ - 1)) := Iff.rfl

/-- The parent of a vertex, as a vertex. -/
def ctPar (n Δ : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.val - 2) / (Δ - 1), lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) j.isLt⟩

/-! ### Tree-ness -/

theorem completeTree_reach_zero {n Δ : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (a : Fin n), a.val = k → (completeTree n Δ).Reachable a ⟨0, hn⟩ := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih a ha
  by_cases h0 : a.val = 0
  · have h1 : a = ⟨0, hn⟩ := Fin.ext h0
    subst h1
    exact SimpleGraph.Reachable.refl _
  · have hadj : (completeTree n Δ).Adj a (ctPar n Δ a) :=
      completeTree_adj.mpr (Or.inl ⟨h0, rfl⟩)
    have hlt : (ctPar n Δ a).val < k := by
      rw [← ha]; exact ct_par_lt h0
    exact hadj.reachable.trans (ih _ hlt _ rfl)

theorem completeTree_connected {n Δ : ℕ} (hn : 1 ≤ n) : (completeTree n Δ).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpre : (completeTree n Δ).Preconnected := fun a b =>
    (completeTree_reach_zero hn _ a rfl).trans (completeTree_reach_zero hn _ b rfl).symm
  first
    | exact ⟨hpre⟩
    | exact (SimpleGraph.connected_iff _).mpr ⟨hpre, ⟨⟨0, hn⟩⟩⟩

/-- Every edge is `s(j, parent j)` for a non-root `j`, so there are at most `n - 1` edges. -/
theorem completeTree_edge_card_le {n Δ : ℕ} (hn : 1 ≤ n) :
    Nat.card (completeTree n Δ).edgeSet ≤ n - 1 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Sym2 (Fin n)),
      S = (Finset.univ.erase (⟨0, hn⟩ : Fin n)).image (fun j => s(j, ctPar n Δ j)) := ⟨_, rfl⟩
  have hsub : (completeTree n Δ).edgeSet ⊆ (S : Set (Sym2 (Fin n))) := by
    intro e
    refine Sym2.ind (fun a b => ?_) e
    intro he
    have hadj : (completeTree n Δ).Adj a b := by
      first
        | exact he
        | simpa using he
    rw [Finset.mem_coe, hS, Finset.mem_image]
    rcases completeTree_adj.mp hadj with ⟨h0, hb⟩ | ⟨h0, ha⟩
    · have hb' : b = ctPar n Δ a := Fin.ext hb
      exact ⟨a, Finset.mem_erase.mpr ⟨fun h => h0 (congrArg Fin.val h), Finset.mem_univ _⟩,
        by rw [hb']⟩
    · have ha' : a = ctPar n Δ b := Fin.ext ha
      exact ⟨b, Finset.mem_erase.mpr ⟨fun h => h0 (congrArg Fin.val h), Finset.mem_univ _⟩,
        by rw [ha']; exact Sym2.eq_swap⟩
  have hScard : S.card ≤ n - 1 := by
    rw [hS]
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  calc Nat.card (completeTree n Δ).edgeSet = (completeTree n Δ).edgeSet.ncard :=
        Nat.card_coe_set_eq _
    _ ≤ (S : Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ n - 1 := hScard

theorem completeTree_isTree {n Δ : ℕ} (hn : 1 ≤ n) (hΔ : 2 ≤ Δ) : (completeTree n Δ).IsTree := by
  have hconn := completeTree_connected (Δ := Δ) hn
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := completeTree_edge_card_le (Δ := Δ) hn
  have hV : Nat.card (Fin n) = n := by simp
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [hV] at h1 ⊢
  omega

/-! ### Degrees -/

theorem ct_child_bounds {Δ j : ℕ} (hΔ : 2 ≤ Δ) :
    (Δ - 1) * ((j - 2) / (Δ - 1)) ≤ j - 2 ∧ j - 2 < (Δ - 1) * ((j - 2) / (Δ - 1)) + (Δ - 1) := by
  have h1 := Nat.div_add_mod (j - 2) (Δ - 1)
  have h2 := Nat.mod_lt (j - 2) (show 0 < Δ - 1 by omega)
  generalize (Δ - 1) * ((j - 2) / (Δ - 1)) = A at h1 ⊢
  generalize (j - 2) % (Δ - 1) = B at h1 h2
  omega

/-- A neighbour of `v` is either its parent (smaller label) or a child (larger label, in the
block of `Δ - 1` consecutive labels belonging to `v`). -/
theorem ct_nbr {n Δ : ℕ} (hΔ : 2 ≤ Δ) {v j : Fin n} (h : (completeTree n Δ).Adj v j) :
    (j.val < v.val ∧ j.val = (v.val - 2) / (Δ - 1)) ∨
    (v.val < j.val ∧ (Δ - 1) * v.val ≤ j.val - 2 ∧ j.val - 2 < (Δ - 1) * v.val + (Δ - 1)) := by
  rcases completeTree_adj.mp h with ⟨h0, hj⟩ | ⟨h0, hv⟩
  · left
    exact ⟨by rw [hj]; exact ct_par_lt h0, hj⟩
  · right
    obtain ⟨b1, b2⟩ := ct_child_bounds (j := j.val) hΔ
    rw [← hv] at b1 b2
    exact ⟨by rw [hv]; exact ct_par_lt h0, b1, b2⟩

/-- An injective key on the neighbours of `v`, with values in `[0, Δ)`: `0` for the parent,
`j - 1 - (Δ - 1) v` for a child `j`. -/
def ctKey (Δ v j : ℕ) : ℕ := if j < v then 0 else j - 1 - (Δ - 1) * v

theorem completeTree_degree_le {n Δ : ℕ} (hΔ : 2 ≤ Δ) [DecidableRel (completeTree n Δ).Adj] (v : Fin n) : (completeTree n Δ).degree v ≤ Δ := by
  have hmaps : Set.MapsTo (fun j : Fin n => ctKey Δ v.val j.val)
      ((completeTree n Δ).neighborFinset v : Set (Fin n)) (Finset.range Δ : Set ℕ) := by
    intro j hj
    have hadj : (completeTree n Δ).Adj v j := by simpa using hj
    rw [Finset.mem_coe, Finset.mem_range]
    show ctKey Δ v.val j.val < Δ
    rcases ct_nbr hΔ hadj with ⟨h1, h2⟩ | ⟨h1, b1, b2⟩
    · have k1 : ctKey Δ v.val j.val = 0 := by unfold ctKey; exact if_pos h1
      rw [k1]; omega
    · have k1 : ctKey Δ v.val j.val = j.val - 1 - (Δ - 1) * v.val := by
        unfold ctKey; exact if_neg (by omega)
      rw [k1]
      generalize (Δ - 1) * v.val = P at b1 b2 ⊢
      omega
  have hinj : Set.InjOn (fun j : Fin n => ctKey Δ v.val j.val)
      ((completeTree n Δ).neighborFinset v : Set (Fin n)) := by
    intro j hj j' hj' heq
    have hadj : (completeTree n Δ).Adj v j := by simpa using hj
    have hadj' : (completeTree n Δ).Adj v j' := by simpa using hj'
    have heq' : ctKey Δ v.val j.val = ctKey Δ v.val j'.val := heq
    apply Fin.ext
    rcases ct_nbr hΔ hadj with ⟨h1, h2⟩ | ⟨h1, b1, b2⟩
    · rcases ct_nbr hΔ hadj' with ⟨h1', h2'⟩ | ⟨h1', b1', b2'⟩
      · rw [h2, h2']
      · have k1 : ctKey Δ v.val j.val = 0 := by unfold ctKey; exact if_pos h1
        have k2 : ctKey Δ v.val j'.val = j'.val - 1 - (Δ - 1) * v.val := by
          unfold ctKey; exact if_neg (by omega)
        rw [k1, k2] at heq'
        have hP : 0 < (Δ - 1) * v.val := Nat.mul_pos (by omega) (by omega)
        generalize (Δ - 1) * v.val = P at heq' hP b1' b2'
        omega
    · rcases ct_nbr hΔ hadj' with ⟨h1', h2'⟩ | ⟨h1', b1', b2'⟩
      · have k1 : ctKey Δ v.val j.val = j.val - 1 - (Δ - 1) * v.val := by
          unfold ctKey; exact if_neg (by omega)
        have k2 : ctKey Δ v.val j'.val = 0 := by unfold ctKey; exact if_pos h1'
        rw [k1, k2] at heq'
        have hP : 0 < (Δ - 1) * v.val := Nat.mul_pos (by omega) (by omega)
        generalize (Δ - 1) * v.val = P at heq' hP b1 b2
        omega
      · have k1 : ctKey Δ v.val j.val = j.val - 1 - (Δ - 1) * v.val := by
          unfold ctKey; exact if_neg (by omega)
        have k2 : ctKey Δ v.val j'.val = j'.val - 1 - (Δ - 1) * v.val := by
          unfold ctKey; exact if_neg (by omega)
        rw [k1, k2] at heq'
        generalize (Δ - 1) * v.val = P at heq' b1 b2 b1' b2'
        omega
  calc (completeTree n Δ).degree v = ((completeTree n Δ).neighborFinset v).card := rfl
    _ ≤ (Finset.range Δ).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Δ := Finset.card_range Δ

/-- The `k`-th child of the root (labels `1..Δ`). -/
def ctChild {n Δ : ℕ} (hΔn : Δ ≤ n - 1) (k : Fin Δ) : Fin n :=
  ⟨k.val + 1, by have := k.isLt; omega⟩

theorem completeTree_degree_root {n Δ : ℕ} (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1) [DecidableRel (completeTree n Δ).Adj] : (completeTree n Δ).degree ⟨0, by omega⟩ = Δ := by
  apply le_antisymm (completeTree_degree_le hΔ _)
  have hinj : Function.Injective (ctChild (n := n) hΔn) := by
    intro a b h
    have h' : a.val + 1 = b.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image (ctChild (n := n) hΔn))
      ⊆ (completeTree n Δ).neighborFinset ⟨0, by omega⟩ := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
    rw [SimpleGraph.mem_neighborFinset]
    refine completeTree_adj.mpr (Or.inr ⟨?_, ?_⟩)
    · show k.val + 1 ≠ 0
      omega
    · show 0 = (k.val + 1 - 2) / (Δ - 1)
      have hk := k.isLt
      exact (Nat.div_eq_of_lt (by omega)).symm
  calc Δ = (Finset.univ : Finset (Fin Δ)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ = (Finset.univ.image (ctChild (n := n) hΔn)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((completeTree n Δ).neighborFinset ⟨0, by omega⟩).card := Finset.card_le_card hsub
    _ = (completeTree n Δ).degree ⟨0, by omega⟩ := rfl

end HeTree
