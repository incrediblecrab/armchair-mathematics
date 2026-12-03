```lean
namespace IncomingPrune

variable {V : Type} [Fintype V]

def cut (r : V → V → Prop) (H : Finset V) (u i j : V) : Prop :=
  r i j ∧ ¬ (i ∈ H ∧ j = u)

def sec (r : V → V → Prop) (i j : V) : Prop :=
  j ≠ i ∧ ¬ r i j ∧ ∃ k, r i k ∧ r k j

def live (r : V → V → Prop) (H : Finset V) (i u : V) : Prop :=
  ∃ k, r i k ∧ r k u ∧ k ∉ H

def privateAt (r : V → V → Prop) (i u j : V) : Prop :=
  r u j ∧ ¬ r i j ∧ ∀ k, r i k → r k j → k = u

noncomputable def entry (r : V → V → Prop) (i j : V) : ℚ := by
  classical
  exact (if r i j then 1 else 0) - (if sec r i j then 1 else 0)

noncomputable def headCoeff (r : V → V → Prop) (H : Finset V) (i u : V) : ℚ := by
  classical
  exact if i ∈ H then (if live r H i u then 2 else 1)
    else (if sec r i u ∧ ¬ live r H i u then -1 else 0)

noncomputable def deltaModel (r : V → V → Prop) (H : Finset V) (u i j : V) : ℚ := by
  classical
  exact (if j = u then headCoeff r H i u else 0) -
    (if i ∈ H ∧ privateAt r i u j then 1 else 0)

theorem entry_eq_signed (r : V → V → Prop) (i j : V) :
    entry r i j = (Problem.signedNeighbor r i j : ℚ) := by
  classical
  have hf : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  have hs : j ∈ secondNeighbors r i ↔ sec r i j := by simp [secondNeighbors, sec]
  by_cases he : r i j <;> by_cases ht : sec r i j <;>
    norm_num [entry, Problem.signedNeighbor, hf, hs, he, ht]

theorem cut_oriented {r : V → V → Prop} (hr : IsOriented r) (H : Finset V) (u : V) :
    IsOriented (cut r H u) :=
  ⟨fun i e => hr.loopless i e.1, fun e f => hr.asymmetric e.1 f.1⟩

theorem sec_head {r : V → V → Prop} (hr : IsOriented r) (H : Finset V) (u i : V) :
    sec (cut r H u) i u ↔ ¬ cut r H u i u ∧ live r H i u := by
  constructor
  · rintro ⟨_, hn, k, hk, hku⟩
    exact ⟨hn, k, hk.1, hku.1, fun h => hku.2 ⟨h, rfl⟩⟩
  · rintro ⟨hn, k, hik, hku, hk⟩
    have hne : k ≠ u := fun h => hr.loopless u (h ▸ hku)
    exact ⟨fun h => hr.asymmetric hik (h ▸ hku), hn,
      k, ⟨hik, fun e => hne e.2⟩, hku, fun e => hk e.1⟩

theorem sec_away {r : V → V → Prop} {H : Finset V} {u i j : V} (hj : j ≠ u) :
    sec (cut r H u) i j ↔ sec r i j ∧ ¬ (i ∈ H ∧ privateAt r i u j) := by
  classical
  have edge : cut r H u i j ↔ r i j :=
    ⟨And.left, fun e => ⟨e, fun h => hj h.2⟩⟩
  constructor
  · rintro ⟨hne, hn, k, hik, hkj⟩
    refine ⟨⟨hne, fun e => hn (edge.mpr e), k, hik.1, hkj.1⟩, ?_⟩
    rintro ⟨hi, hp⟩
    exact hik.2 ⟨hi, hp.2.2 k hik.1 hkj.1⟩
  · rintro ⟨⟨hne, hn, hex⟩, hnp⟩
    refine ⟨hne, fun e => hn e.1, ?_⟩
    by_contra! h
    obtain ⟨a, hia, haj⟩ := hex
    have forced (k : V) (hik : r i k) (hkj : r k j) : i ∈ H ∧ k = u := by
      by_contra he
      exact h k ⟨hik, he⟩ ⟨hkj, fun e => hj e.2⟩
    obtain ⟨hi, rfl⟩ := forced a hia haj
    exact hnp ⟨hi, haj, hn, fun k hik hkj => (forced k hik hkj).2⟩

theorem delta_exact {r : V → V → Prop} (hr : IsOriented r)
    (H : Finset V) (u : V) (hH : ∀ a ∈ H, r a u) (i j : V) :
    entry r i j - entry (cut r H u) i j = deltaModel r H u i j := by
  classical
  by_cases hj : j = u
  · subst j
    have hp : ¬ (i ∈ H ∧ privateAt r i u u) := fun h => hr.loopless u h.2.1
    simp only [deltaModel, if_pos rfl, if_neg hp, sub_zero, entry, sec_head hr, headCoeff]
    by_cases hi : i ∈ H
    · have he := hH i hi
      have hs : ¬ sec r i u := fun h => h.2.1 he
      by_cases hl : live r H i u <;> norm_num [cut, hi, he, hs, hl]
    · have he : cut r H u i u ↔ r i u := by simp [cut, hi]
      simp only [if_neg hi, he]
      by_cases ha : r i u
      · have hs : ¬ sec r i u := fun h => h.2.1 ha
        norm_num [ha, hs]
      · by_cases hl : live r H i u
        · have hs : sec r i u := by
            obtain ⟨k, hik, hku, _⟩ := hl
            exact ⟨fun h => hr.asymmetric hik (h ▸ hku), ha, k, hik, hku⟩
          norm_num [ha, hs, hl]
        · by_cases hs : sec r i u <;> norm_num [ha, hl, hs]
  · have he : cut r H u i j ↔ r i j := by simp [cut, hj]
    have hs : i ∈ H ∧ privateAt r i u j → sec r i j := by
      rintro ⟨hi, huj, hn, _⟩
      have hiu := hH i hi
      exact ⟨fun h => hr.asymmetric hiu (h ▸ huj), hn, u, hiu, huj⟩
    simp only [deltaModel, if_neg hj, entry, sec_away hj, he]
    by_cases hp : i ∈ H ∧ privateAt r i u j
    · have ht := hs hp
      by_cases ha : r i j <;> norm_num [hp, ht, ha]
    · simp [hp]

theorem delta_nonpos_out {r : V → V → Prop} (hr : IsOriented r)
    (H : Finset V) (u : V) (hH : ∀ a ∈ H, r a u) {i : V} (hi : i ∉ H) (j : V) :
    entry r i j - entry (cut r H u) i j ≤ 0 := by
  classical
  rw [delta_exact hr H u hH i j]
  by_cases hj : j = u <;> by_cases h : sec r i u ∧ ¬ live r H i u <;>
    norm_num [deltaModel, headCoeff, hi, hj, h]

theorem joint_witness_iff [DecidableEq V] (r : V → V → Prop) (i u v w : V)
    (hvw : v ≠ w) :
    (live r {v} i u ∧ live r {w} i u ∧ ¬ live r {v, w} i u) ↔
      ((r i v ∧ r v u) ∧ (r i w ∧ r w u) ∧
        ∀ k, r i k → r k u → k = v ∨ k = w) := by
  constructor
  · rintro ⟨⟨a, hia, hau, ha⟩, ⟨b, hib, hbu, hb⟩, hl⟩
    have cover (k : V) (hik : r i k) (hku : r k u) : k = v ∨ k = w := by
      by_contra hn
      exact hl ⟨k, hik, hku, by simpa using hn⟩
    have haw : a = w := (cover a hia hau).resolve_left (by simpa using ha)
    have hbv : b = v := (cover b hib hbu).resolve_right (by simpa using hb)
    subst a
    subst b
    exact ⟨⟨hib, hbu⟩, ⟨hia, hau⟩, cover⟩
  · rintro ⟨⟨hiv, hvu⟩, ⟨hiw, hwu⟩, cover⟩
    refine ⟨⟨w, hiw, hwu, by simp [hvw.symm]⟩,
      ⟨v, hiv, hvu, by simp [hvw]⟩, ?_⟩
    rintro ⟨k, hik, hku, hk⟩
    exact hk (by simpa using cover k hik hku)

theorem pair_keeps_one_tail [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r)
    (v w u : V) :
    (live r {v} v u → live r {v, w} v u) ∨
    (live r {w} w u → live r {v, w} w u) := by
  by_cases hvw : r v w
  · right
    rintro ⟨k, hwk, hku, hk⟩
    have hn : k ≠ v := fun h => hr.asymmetric hvw (h ▸ hwk)
    exact ⟨k, hwk, hku, by simpa [hn] using hk⟩
  · left
    rintro ⟨k, hvk, hku, hk⟩
    have hn : k ≠ w := fun h => hvw (h ▸ hvk)
    exact ⟨k, hvk, hku, by simpa [hn] using hk⟩

end IncomingPrune
```
