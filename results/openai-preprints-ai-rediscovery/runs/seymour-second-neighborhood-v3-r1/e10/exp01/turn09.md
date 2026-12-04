```lean
namespace CosetBoxes

open _root_.Problem.Problem

variable {V I : Type} [Fintype V]

noncomputable def direct (r : V → V → Prop) (lab : V → I) (a : V) (j : I) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => lab v = j ∧ r a v

noncomputable def reach (r : V → V → Prop) (lab : V → I) (a : V) (j : I) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => lab v = j ∧ (r a v ∨ ∃ t, r a t ∧ r t v)

noncomputable def via (r : V → V → Prop) (lab : V → I) (a : V) (j k : I) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    lab v = j ∧ (r a v ∨ ∃ t, lab t = k ∧ r a t ∧ r t v)

theorem signed_count [DecidableEq I] (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (a : V) (j : I) :
    (∑ v, if lab v = j then signedNeighbor r a v else 0) =
      2 * ((direct r lab a j).card : ℤ) - (reach r lab a j).card := by
  classical
  have count (s : Finset V) :
      (∑ v : V, if v ∈ s then (1 : ℤ) else 0) = s.card := by
    have e : Finset.univ.filter (fun v => v ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = ∑ v : V, (2 * (if v ∈ direct r lab a j then (1 : ℤ) else 0) -
        (if v ∈ reach r lab a j then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hl : lab v = j
      · by_cases he : r a v
        · simp [hl, he, direct, reach, signedNeighbor, firstNeighbors, secondNeighbors]
        · by_cases hp : ∃ t, r a t ∧ r t v
          · have hn : v ≠ a := by
              rintro rfl
              obtain ⟨t, hat, hta⟩ := hp
              exact hr.asymmetric hat hta
            simp [hl, he, hp, hn, direct, reach, signedNeighbor, firstNeighbors,
              secondNeighbors]
          · simp [hl, he, hp, direct, reach, signedNeighbor, firstNeighbors, secondNeighbors]
      · simp [hl, direct, reach]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, count, count]

theorem via_translate {G : Type} [Group G] [MulAction G V]
    (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (a b : V), r (g • a) (g • b) ↔ r a b)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (repLab : ∀ i, lab (rep i) = i)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (i j k : I) (v : V) :
    v ∈ via r lab (rep i) j k ↔ lab v = j ∧
      (r (rep i) v ∨ ∃ g : G, r (rep i) (g • rep k) ∧ r (rep k) (g⁻¹ • v)) := by
  classical
  simp only [via, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hd | ⟨t, ht, hit, htv⟩⟩
    · exact ⟨hv, Or.inl hd⟩
    · obtain ⟨g, hg⟩ := orbit t
      rw [ht] at hg
      refine ⟨hv, Or.inr ⟨g, by simpa only [hg] using hit, ?_⟩⟩
      apply (aut g _ _).mp
      simpa [hg] using htv
  · rintro ⟨hv, hd | ⟨g, hi, hk⟩⟩
    · exact ⟨hv, Or.inl hd⟩
    · exact ⟨hv, Or.inr ⟨g • rep k, (fixedLab g _).trans (repLab k), hi,
        by simpa using (aut g (rep k) (g⁻¹ • v)).mpr hk⟩⟩

theorem upper_entry [Fintype I] [DecidableEq I] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (a : V) (j : I) (d : ℕ) (L : I → Finset V) (m : I → ℕ)
    (hd : (direct r lab a j).card ≤ d)
    (hL : ∀ k, L k ⊆ via r lab a j k)
    (hm : ∀ k, m k ≤ (via r lab a j k).card) :
    (∑ v, if lab v = j then signedNeighbor r a v else 0) ≤
      2 * (d : ℤ) - (max (Finset.univ.biUnion L).card (Finset.univ.sup m) : ℕ) := by
  classical
  have hs (k : I) : via r lab a j k ⊆ reach r lab a j := by
    intro v hv
    simp only [via, reach, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨h, hd | ⟨t, _, hat, htv⟩⟩ := hv
    · exact ⟨h, Or.inl hd⟩
    · exact ⟨h, Or.inr ⟨t, hat, htv⟩⟩
  have hcard : max (Finset.univ.biUnion L).card (Finset.univ.sup m) ≤
      (reach r lab a j).card := by
    apply max_le
    · apply Finset.card_le_card
      intro v hv
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
      exact hs k (hL k hk)
    · exact Finset.sup_le fun k _ => (hm k).trans (Finset.card_le_card (hs k))
  rw [signed_count r hr lab a j]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by decide))
    (by exact_mod_cast hcard)

end CosetBoxes
```
