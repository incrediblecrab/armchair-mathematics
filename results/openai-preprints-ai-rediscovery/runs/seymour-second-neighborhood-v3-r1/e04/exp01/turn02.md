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

theorem entry_eq_signed (r : V → V → Prop) (i j : V) :
    entry r i j = (Problem.signedNeighbor r i j : ℚ) := by
  classical
  simp [entry, sec, Problem.signedNeighbor, firstNeighbors, secondNeighbors]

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

theorem sec_away {r : V → V → Prop} (hr : IsOriented r)
    {H : Finset V} {u i j : V} (hH : ∀ a ∈ H, r a u) (hj : j ≠ u) :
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
    entry r i j - entry (cut r H u) i j =
      (if j = u then headCoeff r H i u else 0) -
      (if i ∈ H ∧ privateAt r i u j then 1 else 0) := by
  classical
  by_cases hj : j = u
  · subst j
    have hp : ¬ (i ∈ H ∧ privateAt r i u u) := fun h => hr.loopless u h.2.1
    simp only [entry, sec_head hr, if_neg hp, sub_zero, if_true, headCoeff]
    by_cases hi : i ∈ H
    · have he := hH i hi
      have hs : ¬ sec r i u := fun h => h.2.1 he
      simp [hi, cut, he, hs]
      split <;> norm_num
    · have he : cut r H u i u ↔ r i u := by simp [cut, hi]
      have hls : live r H i u → ¬ r i u → sec r i u := by
        rintro ⟨k, hik, hku, _⟩ hn
        exact ⟨fun h => hr.asymmetric hik (h ▸ hku), hn, k, hik, hku⟩
      simp only [if_neg hi, he]
      split_ifs <;> first | norm_num | grind [sec]
  · have he : cut r H u i j ↔ r i j := by simp [cut, hj]
    have hs : i ∈ H ∧ privateAt r i u j → sec r i j := by
      rintro ⟨hi, huj, hn, _⟩
      have hiu := hH i hi
      exact ⟨fun h => hr.asymmetric hiu (h ▸ huj), hn, u, hiu, huj⟩
    simp only [entry, he, sec_away hr hH hj, if_neg hj]
    split_ifs <;> first | norm_num | grind

end IncomingPrune
```
