```lean
theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

noncomputable def triEnum {ι K : Type} [Fintype ι] [CommSemiring K]
    (accept : Finset ι → Prop) : MvPolynomial ι K := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset ι).powerset,
    if accept s then ∏ e ∈ s, X e else 0

theorem triEnum_layer {ι K : Type} [Fintype ι] [CommSemiring K] (m : ℕ)
    (accept good : Finset ι → Prop) (h : ∀ s, s.card = m ∧ accept s ↔ good s) :
    homogeneousComponent m (triEnum (K := K) accept) = triEnum (K := K) good := by
  classical
  unfold triEnum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ e ∈ s, (X e : MvPolynomial ι K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun e => (X e : MvPolynomial ι K))
      (fun _ => 1) (fun e _ => isHomogeneous_X K e)
  have hc : homogeneousComponent m (∏ e ∈ s, (X e : MvPolynomial ι K)) =
      if m = s.card then ∏ e ∈ s, X e else 0 := homogeneousComponent_of_mem hh
  by_cases hg : good s
  · obtain ⟨hs, ha⟩ := (h s).mpr hg
    rw [if_pos ha, if_pos hg, hc, if_pos hs.symm]
  · by_cases ha : accept s
    · have hn : m ≠ s.card := fun he => hg ((h s).mp ⟨he.symm, ha⟩)
      rw [if_pos ha, if_neg hg, hc, if_neg hn]
    · rw [if_neg ha, if_neg hg, map_zero]

theorem tri_matching_layer {ι K : Type} [Fintype ι] [CommSemiring K] {m : ℕ}
    (p : ι → Fin 3 → Fin m) :
    homogeneousComponent m (triEnum (K := K) (fun s =>
      ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card))) =
    triEnum (K := K) (fun s => ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)) :=
  triEnum_layer _ _ _ (tri_layer_criterion p)

theorem tri_packed_port {W : Type} {k : ℕ}
    (p : Fin k × Fin 3 → W) (hp : Function.Injective p)
    (ports : Fin k → Finset W) (hd : ∀ a, (ports a).card ≤ 2)
    (s : Finset (Fin k)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∃ j : Fin 3, p (a,j) ∉ s.biUnion ports := by
  classical
  by_contra! h
  have hsub : (s ×ˢ (Finset.univ : Finset (Fin 3))).image p ⊆ s.biUnion ports := by
    intro w hw
    obtain ⟨⟨a,j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    exact h a (Finset.mem_product.mp hj).1 j
  have h₁ := Finset.card_le_card hsub
  have h₂ : (s.biUnion ports).card ≤ ∑ _i ∈ s, 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hd i)
  simp [Finset.card_image_of_injective _ hp] at h₁ h₂
  have hpos := Finset.card_pos.mpr hs
  omega

theorem tri_packing_rank {K W : Type} [Field K] [DecidableEq W] {k t : ℕ}
    (p : Fin k × Fin 3 → W) (hp : Function.Injective p)
    (ports : Fin k → Finset W) (hd : ∀ a, (ports a).card ≤ 2)
    (D : Fin k → W → K) (hD : ∀ i w, w ∉ ports i → D i w = 0)
    (B : Fin k → Fin t → K) (A : Fin t → W → K)
    (he : ∀ i a j, (if a = i then 1 else 0) - D i (p (a,j)) =
      ∑ q, B i q * A q (p (a,j))) : k ≤ t := by
  classical
  let L : (Fin t → K) →ₗ[K] (W → K) :=
    { toFun := fun c => ∑ j, c j • A j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro x y; simp [Finset.smul_sum, smul_smul] }
  have hi : LinearIndependent K (L ∘ B) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra h₀
    let s := Finset.univ.filter (fun a => c a ≠ 0)
    have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
    obtain ⟨a, ha, j, hj⟩ := tri_packed_port p hp ports hd s ⟨i, hs⟩
    have hz (l : Fin k) : c l * D l (p (a,j)) = 0 := by
      by_cases hl : c l = 0
      · simp [hl]
      · have hls : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
        have hn : p (a,j) ∉ ports l := fun hw => hj (Finset.mem_biUnion.mpr ⟨l, hls, hw⟩)
        simp [hD l _ hn]
    have hv (l : Fin k) : L (B l) (p (a,j)) = (if a = l then 1 else 0) - D l (p (a,j)) := by
      simpa [L, Finset.sum_apply] using (he l a j).symm
    have hca : c a = 0 := by
      simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hv, mul_sub, hz, mul_ite] using congrFun hc (p (a,j))
    exact (Finset.mem_filter.mp ha).2 hca
  simpa using (LinearIndependent.of_comp L hi).fintype_card_le_finrank
```
