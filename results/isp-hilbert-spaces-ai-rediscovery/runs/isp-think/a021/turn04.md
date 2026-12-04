```lean
set_option maxHeartbeats 1500000 in
theorem notP_of_saturated_invariant_gap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (L K : Submodule ℂ H) (hLK : L < K)
    (hLc : IsClosed (L : Set H)) (hKc : IsClosed (K : Set H))
    (hLi : ∀ x ∈ L, T x ∈ L) (hKi : ∀ x ∈ K, T x ∈ K)
    (hgap : ∀ G : Submodule ℂ H, IsClosed (G : Set H) →
      (∀ x ∈ G, T x ∈ G) → L ≤ G → G ≤ K → G = L ∨ G = K)
    (hsat : ∀ x ∈ K, ∀ c : ℂ, T x - c • x ∈ L → x ∈ L) : ¬ P := by
  classical
  have eigen {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
      ∃ (c : ℂ) (v : V), v ≠ 0 ∧ f v = c • v := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, Module.End.HasEigenvalue f c := by
      first | exact Module.End.exists_eigenvalue f | exact?
    obtain ⟨v, hv, hn⟩ : ∃ v ∈ Module.End.eigenspace f c, v ≠ (0 : V) := by
      first
      | exact hc.exists_hasEigenvector
      | by_contra! hall
        apply hc
        refine le_antisymm ?_ bot_le
        intro y hy
        simpa only [Submodule.mem_bot] using hall y hy
    exact ⟨c, v, hn, Module.End.mem_eigenspace_iff.mp hv⟩
  haveI : IsClosed (K : Set H) := hKc
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let D : Submodule ℂ K := L.comap K.subtype
  haveI : IsClosed (D : Set K) := hLc.preimage continuous_subtype_val
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let E : Submodule ℂ K := Dᗮ
  haveI : IsClosed (E : Set K) := D.isClosed_orthogonal
  letI : CompleteSpace E := IsClosed.completeSpace_coe
  let S : K →L[ℂ] K :=
    (T.comp K.subtypeL).codRestrict K (fun x => hKi x x.property)
  let π : K →L[ℂ] E := E.subtypeL.adjoint
  let Q : E →L[ℂ] E := (π.comp S).comp E.subtypeL
  have pair (w : E) (x : K) : inner ℂ w (π x) = inner ℂ (w : K) x :=
    E.subtypeL.adjoint_inner_right w x
  have sep (a b : E) (h : ∀ w : E, inner ℂ w a = inner ℂ w b) : a = b := by
    have hz : inner ℂ (a - b) (a - b) = 0 := by
      rw [inner_sub_right, h (a - b), sub_self]
    apply sub_eq_zero.mp
    first
    | simpa only [inner_self_eq_zero] using hz
    | apply Subtype.ext
      apply Subtype.ext
      simpa using hz
  have proj (v : E) : π (v : K) = v := sep _ _ (fun w => pair w v)
  have kerπ (x : K) : π x = 0 ↔ x ∈ D := by
    constructor
    · intro hx
      have ho : x ∈ Eᗮ := by
        apply (E.mem_orthogonal x).mpr
        intro w hw
        let v : E := ⟨w, hw⟩
        change inner ℂ (v : K) x = 0
        rw [← pair v x, hx, inner_zero_right]
      change x ∈ Dᗮᗮ at ho
      rwa [D.orthogonal_orthogonal] at ho
    · intro hx
      apply sep
      intro w
      rw [pair, inner_zero_right]
      exact inner_eq_zero_symm.mp ((D.mem_orthogonal (w : K)).mp w.property x hx)
  have intertwine (x : K) : π (S x) = Q (π x) := by
    have hd : x - (π x : K) ∈ D := (kerπ _).mp (by rw [map_sub, proj, sub_self])
    have hs : S (x - (π x : K)) ∈ D := hLi _ hd
    have he := (kerπ _).mpr hs
    rw [map_sub, map_sub, sub_eq_zero] at he
    exact he
  obtain ⟨x, hxK, hxL⟩ : ∃ x ∈ K, x ∉ L := by
    by_contra! h
    exact hLK.not_ge h
  have hpx : π (⟨x, hxK⟩ : K) ≠ 0 := fun h => hxL ((kerπ _).mp h)
  letI : Nontrivial E := ⟨⟨_, _, hpx⟩⟩
  have hdim : ¬ FiniteDimensional ℂ E := by
    intro hfd
    letI : FiniteDimensional ℂ E := hfd
    obtain ⟨c, v, hne, he⟩ := eigen Q.toLinearMap
    change Q v = c • v at he
    have hd : S (v : K) - c • (v : K) ∈ D := (kerπ _).mp (by
      rw [map_sub, map_smul, intertwine, proj, he, sub_self])
    have hvD : (v : K) ∈ D := hsat _ (v : K).property c hd
    exact hne ((proj v).symm.trans ((kerπ _).mpr hvD))
  intro hP
  obtain ⟨V, hVc, hVb, hVt, hVi⟩ := hP E hdim Q
  let B := V.comap π.toLinearMap
  let G := B.map K.subtype
  have hB : IsClosed (B : Set K) := hVc.preimage π.continuous
  have closedMap : IsClosedMap ((↑) : K → H) := by
    first
    | exact hKc.isClosedEmbedding_subtypeVal.isClosedMap
    | exact hKc.isClosedMap_subtype_val
    | exact?
  have hGc : IsClosed (G : Set H) := closedMap _ hB
  have memG (v : K) : (v : H) ∈ G ↔ π v ∈ V := by
    constructor
    · rintro ⟨w, hw, he⟩
      have he' : w = v := Subtype.ext he
      subst w
      exact hw
    · exact fun h => ⟨v, h, rfl⟩
  have hGi : ∀ z ∈ G, T z ∈ G := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨S w, ?_, rfl⟩
    change π (S w) ∈ V
    rw [intertwine]
    exact hVi _ hw
  have hLG : L ≤ G := by
    intro z hz
    let w : K := ⟨z, hLK.le hz⟩
    apply (memG w).mpr
    rw [(kerπ w).mpr hz]
    exact V.zero_mem
  have hGK : G ≤ K := by
    rintro z ⟨w, _, rfl⟩
    exact w.property
  rcases hgap G hGc hGi hLG hGK with h | h
  · apply hVb
    refine le_antisymm ?_ bot_le
    intro v hv
    have hm : ((v : K) : H) ∈ L := by
      rw [← h]
      exact (memG (v : K)).mpr (by rwa [proj])
    have hz : v = 0 := (proj v).symm.trans ((kerπ _).mpr hm)
    simpa only [Submodule.mem_bot] using hz
  · apply hVt
    refine le_antisymm le_top ?_
    intro v _
    have hm : ((v : K) : H) ∈ G := by rw [h]; exact (v : K).property
    simpa only [proj] using (memG (v : K)).mp hm
```
