```lean
namespace JointDeletion

open _root_.Problem.Problem

variable {V : Type} [Fintype V] [DecidableEq V]

def Prunes (r : V → V → Prop) (B : V → V → ℚ) : Prop :=
  ∀ i (T : Finset V), T.Nonempty → T ⊆ firstNeighbors r i → ∀ k,
    (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i) \
        PrivateCut.cover r (firstNeighbors r i \ T), B j k ≤
      2 * ∑ u ∈ T, B u k

theorem prunes_of_proper (r : V → V → Prop) (B : V → V → ℚ)
    (full : ∀ i k, (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i), B j k =
      2 * ∑ j ∈ firstNeighbors r i, B j k)
    (proper : ∀ i (U : Finset V), U ⊆ firstNeighbors r i → U ≠ firstNeighbors r i →
      ∀ k, 2 * ∑ j ∈ U, B j k ≤ ∑ j ∈ PrivateCut.cover r U, B j k) :
    Prunes r B := by
  classical
  intro i T hne hT k
  let F := firstNeighbors r i
  let U := F \ T
  have hUF : U ⊆ F := Finset.sdiff_subset
  have hne' : U ≠ F := by
    obtain ⟨t, ht⟩ := hne
    intro he
    have hu : t ∈ U := he.symm ▸ hT ht
    exact (Finset.mem_sdiff.mp hu).2 ht
  have hc : PrivateCut.cover r U ⊆ PrivateCut.cover r F := by
    intro j hj
    simp only [PrivateCut.cover, Finset.mem_union, Finset.mem_biUnion] at hj ⊢
    rcases hj with hj | ⟨t, ht, hj⟩
    · exact Or.inl (hUF hj)
    · exact Or.inr ⟨t, hUF ht, hj⟩
  have h₁ := Finset.sum_sdiff (f := fun j => B j k) hc
  have h₂ := Finset.sum_sdiff (f := fun j => B j k) hT
  have h₃ := proper i U hUF hne' k
  have h₄ := full i k
  dsimp only [U, F] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄]

private theorem singleton_cut {r : V → V → Prop} {B : V → V → ℚ}
    (cut : Prunes r B) (i d : V) (hid : r i d) (k : V) :
    (if i = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r i d, B j k ≤
      2 * B d k := by
  classical
  have hd : d ∈ firstNeighbors r i := by simpa [firstNeighbors] using hid
  have h := cut i {d} (by simp) (Finset.singleton_subset_iff.mpr hd) k
  have eq : PrivateCut.lost r i d =
      PrivateCut.cover r (firstNeighbors r i) \
      PrivateCut.cover r (firstNeighbors r i \ {d}) := by
    ext j
    simp only [PrivateCut.lost, PrivateCut.cover, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_singleton, and_comm]
  rw [eq]
  simpa only [Finset.sum_singleton] using h

noncomputable def losses (r : V → V → Prop) (i d e : V) : Finset V := by
  classical
  exact (secondNeighbors r i).filter fun j =>
    j ≠ d ∧ j ≠ e ∧ ∀ t, r i t → r t j → t = d ∨ t = e

private theorem forced_owner {r : V → V → Prop} {i j d e : V}
    (noPrivate : ∀ a, r a e → PrivateCut.priv r a e = ∅)
    (hje : j ≠ e) (hij : ¬ r i j) (path : ∃ t, r i t ∧ r t j)
    (owners : ∀ t, r i t → r t j → t = d ∨ t = e) :
    r i d ∧ r d j := by
  classical
  by_contra hn
  have uniqueE (t : V) (hit : r i t) (htj : r t j) : t = e := by
    rcases owners t hit htj with h | h
    · subst t
      exact (hn ⟨hit, htj⟩).elim
    · exact h
  obtain ⟨t, hit, htj⟩ := path
  have et := uniqueE t hit htj
  have hie : r i e := et ▸ hit
  have hej : r e j := et ▸ htj
  have hm := (PrivateCut.mem_priv r i e j hie).mpr ⟨hje, hij, hej, uniqueE⟩
  simpa [noPrivate i hie] using hm

theorem joint_loss_bound {r : V → V → Prop} {B : V → V → ℚ}
    (hB : ∀ j k, 0 ≤ B j k) (cut : Prunes r B)
    (i d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0) :
    ((losses r i d e).card : ℚ) ≤ 4 * min (B d e) (B e d) := by
  classical
  have single := singleton_cut cut
  have emptyPriv (v : V) (hv : B v v = 0) (a : V) (hav : r a v) :
      PrivateCut.priv r a v = ∅ := by
    apply Finset.card_eq_zero.mp
    have h := PrivateCut.card_budget r B hB single a v hav
    rw [hv, mul_zero] at h
    exact_mod_cast (le_antisymm h (by positivity))
  let L := losses r i d e
  change (L.card : ℚ) ≤ _
  by_cases hem : L = ∅
  · simpa [hem] using
      (mul_nonneg (show (0 : ℚ) ≤ 4 by norm_num) (le_min (hB d e) (hB e d)))
  have data (j : V) (hj : j ∈ L) :
      ¬ r i j ∧ (∀ t, r i t → r t j → t = d ∨ t = e) ∧
      (r i d ∧ r d j) ∧ (r i e ∧ r e j) := by
    change j ∈ losses r i d e at hj
    simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨_, hn, hp⟩, hjd, hje, ho⟩ := hj
    exact ⟨hn, ho, forced_owner (emptyPriv e hee) hje hn hp ho,
      forced_owner (emptyPriv d hdd) hjd hn hp (fun t ha hb => (ho t ha hb).symm)⟩
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  let F := firstNeighbors r i
  let T : Finset V := {d, e}
  have memF (u : V) : u ∈ F ↔ r i u := by simp [F, firstNeighbors]
  have sub : T ⊆ F := by
    intro t ht
    have h := data j₀ hj₀
    rcases (show t = d ∨ t = e by simpa [T] using ht) with htd | hte
    · exact htd ▸ (memF d).mpr h.2.2.1.1
    · exact hte ▸ (memF e).mpr h.2.2.2.1
  have memC (U : Finset V) (j : V) :
      j ∈ PrivateCut.cover r U ↔ j ∈ U ∨ ∃ t ∈ U, r t j := by
    simp [PrivateCut.cover, firstNeighbors]
  have hL : L ⊆ PrivateCut.cover r F \ PrivateCut.cover r (F \ T) := by
    intro j hj
    obtain ⟨hn, ho, ⟨hid, hdj⟩, _⟩ := data j hj
    refine Finset.mem_sdiff.mpr ⟨(memC F j).mpr (Or.inr ⟨d, (memF d).mpr hid, hdj⟩), ?_⟩
    intro hc
    rcases (memC (F \ T) j).mp hc with h | ⟨t, ht, htj⟩
    · exact hn ((memF j).mp (Finset.mem_sdiff.mp h).1)
    · obtain ⟨htF, htT⟩ := Finset.mem_sdiff.mp ht
      exact htT (by simpa [T] using ho t ((memF t).mp htF) htj)
  have upper (k : V) : ∑ j ∈ L, B j k ≤ 2 * (B d k + B e k) := by
    have h := cut i T (by simp [T]) sub k
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hL (fun j _ _ => hB j k)
    have hδ : (0 : ℚ) ≤ (if i = k then 1 else 0) := by split <;> norm_num
    change _ + (∑ j ∈ PrivateCut.cover r F \ PrivateCut.cover r (F \ T), B j k) ≤ _ at h
    rw [show (∑ j ∈ T, B j k) = B d k + B e k by simp [T, hde]] at h
    linarith only [hs, h, hδ]
  have lower (k : V) (hk : ∀ j ∈ L, r k j) :
      (L.card : ℚ) ≤ 2 * ∑ j ∈ L, B j k := by
    have step (j : V) (hj : j ∈ L) : (1 : ℚ) ≤ 2 * B j k := by
      have hh : 1 + ∑ t ∈ PrivateCut.lost r k j, B t k ≤ 2 * B j k := by
        simpa using single k j (hk j hj) k
      linarith only [hh, Finset.sum_nonneg (s := PrivateCut.lost r k j) (fun t _ => hB t k)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      using Finset.sum_le_sum step
  have hd := lower d (fun j hj => (data j hj).2.2.1.2)
  have he := lower e (fun j hj => (data j hj).2.2.2.2)
  have ud := upper d
  have ue := upper e
  rw [hdd] at ud
  rw [hee] at ue
  rcases le_total (B d e) (B e d) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem second_after_pair (r : V → V → Prop) (d e : V)
    (i j : {t : V // t ≠ d ∧ t ≠ e}) :
    j ∈ secondNeighbors (fun a b : {t : V // t ≠ d ∧ t ≠ e} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val ∧ j.val ∉ losses r i.val d e := by
  classical
  simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    have old : j.val ≠ i.val ∧ ¬ r i.val j.val ∧ ∃ u, r i.val u ∧ r u j.val :=
      ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
    refine ⟨old, ?_⟩
    rintro ⟨_, _, _, hall⟩
    exact (hall t.val hit htj).elim t.property.1 t.property.2
  · rintro ⟨old, hl⟩
    refine ⟨fun h => old.1 (congrArg Subtype.val h), old.2.1, ?_⟩
    by_contra hn
    apply hl
    refine ⟨old, j.property.1, j.property.2, fun t hit htj => ?_⟩
    by_cases h : t = d
    · exact Or.inl h
    · apply Or.inr
      by_contra he
      exact hn ⟨⟨t, h, he⟩, hit, htj⟩

theorem jacobi_blocks {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (M B : Matrix (D ⊕ H) (D ⊕ H) ℚ) (hMB : M * B = 1) :
    (M.submatrix Sum.inr Sum.inr).det = M.det * (B.submatrix Sum.inl Sum.inl).det := by
  let T : Matrix (D ⊕ H) (D ⊕ H) ℚ := Matrix.fromBlocks 1 0
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)
  have hTB : T * B = Matrix.fromBlocks (B.submatrix Sum.inl Sum.inl)
        (B.submatrix Sum.inl Sum.inr) 0 1 := by
    ext i j
    cases i with
    | inl a =>
      have row : T (Sum.inl a) = (1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) (Sum.inl a) := by
        funext k
        cases k <;> simp [T, Matrix.fromBlocks, Matrix.one_apply]
      change (∑ k, T (Sum.inl a) k * B k j) = _
      rw [row]
      change ((1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) * B) (Sum.inl a) j = _
      rw [one_mul]
      cases j <;> rfl
    | inr b =>
      have row : T (Sum.inr b) = M (Sum.inr b) := by
        funext k
        cases k <;> rfl
      change (∑ k, T (Sum.inr b) k * B k j) = _
      rw [row]
      change (M * B) (Sum.inr b) j = _
      rw [hMB]
      cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hd := congrArg Matrix.det hTB
  rw [Matrix.det_mul, show T.det = (M.submatrix Sum.inr Sum.inr).det by
    simp [T, Matrix.det_fromBlocks_zero₁₂], Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hd
  have hinv := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  calc
    _ = ((M.submatrix Sum.inr Sum.inr).det * B.det) * M.det := by
      rw [mul_assoc, mul_comm B.det M.det, hinv, mul_one]
    _ = _ := by rw [hd, mul_comm]

end JointDeletion
```
