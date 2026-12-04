```lean
noncomputable def swLayer (R : Type) [Fintype R] (h : ℕ) : Finset (Finset R) :=
  Finset.univ.powersetCard h

noncomputable def swUp {R : Type} [Fintype R] (S : Finset R) : Finset (Finset R) :=
  Sᶜ.image (fun r => insert r S)

noncomputable def swDown {R : Type} (T : Finset R) : Finset (Finset R) :=
  T.image (fun r => T.erase r)

theorem sw_mem_layer {R : Type} [Fintype R] {h : ℕ} {S : Finset R} :
    S ∈ swLayer R h ↔ S.card = h := by
  simp [swLayer]

theorem sw_incidence {R : Type} [Fintype R] {S T : Finset R} :
    T ∈ swUp S ↔ S ∈ swDown T := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_insert_self _ _,
      Finset.erase_insert (Finset.mem_compl.mp hr)⟩
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_compl.mpr (by simp),
      Finset.insert_erase hr⟩

theorem sw_up_step {R : Type} [Fintype R] {S T : Finset R} (ht : T ∈ swUp S) :
    T.card = S.card + 1 := by
  classical
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)

theorem sw_up_card {R : Type} [Fintype R] (S : Finset R) :
    (swUp S).card = Fintype.card R - S.card := by
  classical
  unfold swUp
  rw [Finset.card_image_of_injOn, Finset.card_compl]
  intro i hi j _ he
  have hm : i ∈ insert j S := he ▸ Finset.mem_insert_self i S
  exact (Finset.mem_insert.mp hm).resolve_right (Finset.mem_compl.mp hi)

theorem sw_down_card {R : Type} (T : Finset R) : (swDown T).card = T.card := by
  classical
  unfold swDown
  apply Finset.card_image_of_injOn
  intro i hi j _ he
  by_contra hn
  have hm : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hn, hi⟩
  rw [← he] at hm
  simpa using hm

theorem sw_transport {R M : Type} [Fintype R] [AddCommMonoid M]
    (h : ℕ) (v : Finset R → Finset R → M) :
    (∑ S ∈ swLayer R h, ∑ T ∈ swUp S, v S T) =
      ∑ T ∈ swLayer R (h+1), ∑ S ∈ swDown T, v S T := by
  classical
  apply Finset.sum_comm'
  intro S T
  simp only [sw_mem_layer]
  constructor
  · rintro ⟨hS, ht⟩
    exact ⟨by rw [sw_up_step ht, hS], sw_incidence.mp ht⟩
  · rintro ⟨hT, hs⟩
    have ht := sw_incidence.mpr hs
    have he := sw_up_step ht
    exact ⟨by omega, ht⟩

#check Finset.sum_comm'
#check Finset.abs_sum_le_sum_abs
#check Finset.sum_boole
#check Finset.card_filter
#check Finset.sum_ite
#check Finset.card_powersetCard
#check Finset.card_image_le
```
