```lean
namespace BookShadow

def vol (h t : ℕ) : ℕ := ∑ j ∈ Finset.range (t + 1), h.choose j

private theorem step (h t : ℕ) :
    vol h (t+1) = vol h t + h.choose (t+1) := Finset.sum_range_succ _ _

private theorem pascal (h t : ℕ) :
    vol (h+1) (t+1) = vol h (t+1) + vol h t := by
  have zero (n : ℕ) : vol n 0 = 1 := by simp [vol]
  induction t with
  | zero => simp [step, zero, Nat.add_assoc]
  | succ t ih =>
    have h1 := step (h+1) (t+1)
    have h2 := step h (t+1)
    have h3 := step h t
    have h4 := Nat.choose_succ_succ h (t+1)
    simp only [Nat.succ_eq_add_one] at h4
    omega

private theorem mono (t : ℕ) : Monotone (fun h => vol h t) := by
  apply monotone_nat_of_le_succ
  intro h
  cases t with
  | zero => simp [vol]
  | succ t => rw [pascal]; omega

private theorem doubling (h t : ℕ) : vol (h+1) t ≤ 2 * vol h t := by
  cases t with
  | zero => simp [vol]
  | succ t =>
    rw [pascal]
    have := step h t
    omega

private theorem scale (H j t : ℕ) :
    2^H * vol (H+j) t ≤ 2^(H+j) * vol H t := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ 2^H * (2 * vol (H+j) t) := Nat.mul_le_mul_left _ (doubling _ _)
      _ = 2 * (2^H * vol (H+j) t) := by ring
      _ ≤ 2 * (2^(H+j) * vol H t) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.add_succ, pow_succ]; ring

private theorem cutoff (h H t : ℕ) :
    2^H * vol h t ≤ 2^H * vol H t + 2^h * vol H t := by
  by_cases hh : h ≤ H
  · exact (Nat.mul_le_mul_left _ (mono t hh)).trans (Nat.le_add_right _ _)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show H ≤ h by omega)
    exact (scale H j t).trans (Nat.le_add_left _ _)

private theorem small_count {V : Type} (C : Finset V) (t : ℕ) :
    (C.powerset.filter (fun K => K.card ≤ t)).card ≤ vol C.card t := by
  classical
  calc
    _ ≤ ((Finset.range (t+1)).biUnion (fun j => C.powersetCard j)).card := by
      apply Finset.card_le_card
      intro K hK
      obtain ⟨hsub, hsize⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hsub, rfl⟩⟩
    _ ≤ ∑ j ∈ Finset.range (t+1), (C.powersetCard j).card := Finset.card_biUnion_le
    _ = _ := by simp [vol]

noncomputable def subsetsThrough {V : Type} (L : Finset (Finset V))
    (W : Finset V) (x : V) (t : ℕ) : Finset (Finset V) := by
  classical
  exact L.filter (fun J => x ∈ J ∧ J ⊆ W ∧ J.card ≤ t+1)

theorem marked_shadow {V : Type} [DecidableEq V] (L : Finset (Finset V))
    (W : Finset V) (x : V) (t H : ℕ) (hw : W.powerset ⊆ L) :
    2^H * (subsetsThrough L W x t).card ≤
      (if x ∈ W then 2^H * vol H t else 0) +
        vol H t * (L.filter (fun J => x ∈ J)).card := by
  classical
  let K := subsetsThrough L W x t
  have memK (J : Finset V) : J ∈ K ↔ J ∈ L ∧ x ∈ J ∧ J ⊆ W ∧ J.card ≤ t+1 := by
    simp [K, subsetsThrough]
  change 2^H * K.card ≤ _
  by_cases hx : x ∈ W
  · rw [if_pos hx]
    have hub : K.card ≤ vol (W.erase x).card t := by
      calc
        K.card = (K.image (fun J => J.erase x)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro J hJ B hB he
          simpa only [Finset.insert_erase ((memK J).mp hJ).2.1,
            Finset.insert_erase ((memK B).mp hB).2.1] using congrArg (insert x) he
        _ ≤ ((W.erase x).powerset.filter (fun J => J.card ≤ t)).card := by
          apply Finset.card_le_card
          intro B hB
          obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨_,hxJ,hs,hc⟩ := (memK J).mp hJ
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · intro y hy
            obtain ⟨hn,hyJ⟩ := Finset.mem_erase.mp hy
            exact Finset.mem_erase.mpr ⟨hn, hs hyJ⟩
          · rw [Finset.card_erase_of_mem hxJ]
            omega
        _ ≤ _ := small_count _ _
    have hlarge : 2^(W.erase x).card ≤ (L.filter (fun J => x ∈ J)).card := by
      calc
        _ = ((W.erase x).powerset.image (insert x)).card := by
          rw [Finset.card_image_of_injOn, Finset.card_powerset]
          intro J hJ B hB he
          have hnJ : x ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ h)).1 rfl
          have hnB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
          simpa [hnJ,hnB] using congrArg (fun A : Finset V => A.erase x) he
        _ ≤ _ := by
          apply Finset.card_le_card
          intro B hB
          obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hB
          refine Finset.mem_filter.mpr ⟨hw (Finset.mem_powerset.mpr ?_), Finset.mem_insert_self _ _⟩
          exact Finset.insert_subset_iff.mpr ⟨hx, fun y hy =>
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ hy)).2⟩
    calc
      _ ≤ 2^H * vol (W.erase x).card t := Nat.mul_le_mul_left _ hub
      _ ≤ 2^H * vol H t + 2^(W.erase x).card * vol H t := cutoff _ _ _
      _ ≤ _ := by
        rw [mul_comm (2^_ : ℕ) (vol H t)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlarge) _
  · have he : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun J hJ =>
      hx (((memK J).mp hJ).2.2.1 ((memK J).mp hJ).2.1)
    simp [he, hx]

end BookShadow
```
