```lean
namespace BookPalm

noncomputable def extensions {V : Type} [DecidableEq V] (x : V)
    (S : Finset (Finset V)) (A : Finset V → Finset V) : Finset (Finset V) :=
  (S.sigma (fun T => ((A T).erase x).powerset)).image
    (fun p => p.1 ∪ insert x p.2)

theorem extensions_card {V : Type} [DecidableEq V] (C : Finset V) {x : V}
    (hx : x ∈ C) (S : Finset (Finset V)) (A : Finset V → Finset V)
    (hd : ∀ T ∈ S, Disjoint T C) (ha : ∀ T ∈ S, A T ⊆ C) :
    (extensions x S A).card = ∑ T ∈ S, 2 ^ ((A T).erase x).card := by
  classical
  unfold extensions
  rw [Finset.card_image_of_injOn, Finset.card_sigma]
  · simp
  · let recover (J : Finset V) : Sigma (fun _ : Finset V => Finset V) :=
      ⟨J \ C, (J ∩ C).erase x⟩
    have leftinv : ∀ p ∈ S.sigma (fun T => ((A T).erase x).powerset),
        recover (p.1 ∪ insert x p.2) = p := by
      rintro ⟨T,K⟩ hp
      obtain ⟨hT, hK⟩ := Finset.mem_sigma.mp hp
      have hk : K ⊆ (A T).erase x := Finset.mem_powerset.mp hK
      have hkC : ∀ y ∈ K, y ∈ C := fun y hy =>
        ha T hT (Finset.mem_erase.mp (hk hy)).2
      have hkx : x ∉ K := fun h => (Finset.mem_erase.mp (hk h)).1 rfl
      have htC : ∀ y ∈ T, y ∉ C := fun _ hy => Finset.disjoint_left.mp (hd T hT) hy
      have h1 : (T ∪ insert x K) \ C = T := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
        grind
      have h2 : ((T ∪ insert x K) ∩ C).erase x = K := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
        grind
      simp only [recover, h1, h2]
    intro p hp q hq hpq
    exact (leftinv p hp).symm.trans ((congrArg recover hpq).trans (leftinv q hq))

def Ind {V : Type} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ y ∈ T, ∀ z ∈ T, ¬ G.Adj y z

noncomputable def free {V : Type} (G : SimpleGraph V) (C T : Finset V) : Finset V := by
  classical
  exact C.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z)

noncomputable def sources {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun T : Finset V =>
    Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
    (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T)

noncomputable def targets {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun J : Finset V =>
    Ind G J ∧ x ∈ J ∧ ∀ z ∈ J \ C, ¬ G.Adj u z)

theorem palm_exact {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u)
    (hC : Ind G C) :
    (targets G C u x).card =
      ∑ T ∈ sources G C u x, 2 ^ ((free G C T).erase x).card := by
  classical
  have smem (T : Finset V) : T ∈ sources G C u x ↔
      Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
      (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T := by simp [sources]
  have tmem (J : Finset V) : J ∈ targets G C u x ↔
      Ind G J ∧ x ∈ J ∧ ∀ z ∈ J \ C, ¬ G.Adj u z := by simp [targets]
  have fmem (T : Finset V) (y : V) :
      y ∈ free G C T ↔ y ∈ C ∧ ∀ z ∈ T, ¬ G.Adj y z := by simp [free]
  have eqn : targets G C u x =
      extensions x (sources G C u x) (free G C) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hI, hxJ, huv⟩ := (tmem J).mp hJ
      let T := J \ C
      let K := (J ∩ C).erase x
      have hTJ : T ⊆ J := fun _ hz => (Finset.mem_sdiff.mp hz).1
      have hT : T ∈ sources G C u x := by
        apply (smem T).mpr
        refine ⟨fun y hy z hz => hI y (hTJ hy) z (hTJ hz),
          fun hu => hI x hxJ u (hTJ hu) (hCu x hx),
          Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp hz).2),
          huv, (fmem T x).mpr ⟨hx, fun z hz => hI x hxJ z (hTJ hz)⟩⟩
      have hK : K ⊆ (free G C T).erase x := by
        intro y hy
        obtain ⟨hne, hcap⟩ := Finset.mem_erase.mp hy
        obtain ⟨hyJ, hyC⟩ := Finset.mem_inter.mp hcap
        exact Finset.mem_erase.mpr ⟨hne, (fmem T y).mpr
          ⟨hyC, fun z hz => hI y hyJ z (hTJ hz)⟩⟩
      refine Finset.mem_image.mpr ⟨⟨T,K⟩, Finset.mem_sigma.mpr
        ⟨hT, Finset.mem_powerset.mpr hK⟩, ?_⟩
      change T ∪ insert x K = J
      ext y
      simp only [T, K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_inter]
      grind
    · intro h
      obtain ⟨⟨T,K⟩, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hT, _, _, hu, hxf⟩ := (smem T).mp ht
      have hf : insert x K ⊆ free G C T := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨hxf, fun y hy => (Finset.mem_erase.mp (Finset.mem_powerset.mp hk hy)).2⟩
      have hc : ∀ y ∈ insert x K, y ∈ C := fun y hy => ((fmem T y).mp (hf hy)).1
      have hcross : ∀ y ∈ insert x K, ∀ z ∈ T, ¬ G.Adj y z :=
        fun y hy => ((fmem T y).mp (hf hy)).2
      apply (tmem _).mpr
      refine ⟨?_, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      · intro y hy z hz
        rcases Finset.mem_union.mp hy with hy | hy <;>
          rcases Finset.mem_union.mp hz with hz | hz
        · exact hT y hy z hz
        · exact fun h => hcross z hz y hy h.symm
        · exact hcross y hy z hz
        · exact hC y (hc y hy) z (hc z hz)
      · intro z hz
        obtain ⟨hz', hzC⟩ := Finset.mem_sdiff.mp hz
        exact hu z ((Finset.mem_union.mp hz').resolve_right (fun h => hzC (hc z h)))
  rw [eqn]
  exact extensions_card C hx _ _ (fun T ht => ((smem T).mp ht).2.2.1)
    (fun T _ y hy => ((fmem T y).mp hy).1)

noncomputable def singletonStates {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun I : Finset V =>
    Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u)

theorem singleton_image {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) :
    singletonStates G u x = (sources G C u x).image (insert u) := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hI,hu,hone⟩ : Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u := by
      simpa [singletonStates] using h
    refine Finset.mem_image.mpr ⟨I.erase u, ?_, Finset.insert_erase hu⟩
    have hd : Disjoint (I.erase u) C := by
      apply Finset.disjoint_left.mpr
      intro y hy hyC
      exact hI y (Finset.mem_erase.mp hy).2 u hu (hCu y hyC)
    have hxf : x ∈ free G C (I.erase u) := by
      apply Finset.mem_filter.mpr
      exact ⟨hx, fun z hz hAdj => (Finset.mem_erase.mp hz).1
        (hone z (Finset.mem_erase.mp hz).2 hAdj)⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, fun y hy z hz =>
      hI y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2,
      Finset.notMem_erase _ _, hd, fun z hz => hI u hu z (Finset.mem_erase.mp hz).2, hxf⟩
  · intro h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,_,_,hu,hx'⟩ : Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
        (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T := by simpa [sources] using hT
    have hfree : ∀ z ∈ T, ¬ G.Adj x z := (Finset.mem_filter.mp hx').2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _, ?_⟩
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with rfl | hy <;>
        rcases Finset.mem_insert.mp hz with rfl | hz
      · simp
      · exact hu z hz
      · exact fun h => hu y hy h.symm
      · exact hi y hy z hz
    · intro z hz ha
      exact (Finset.mem_insert.mp hz).resolve_right (fun ht => hfree z ht ha)

theorem singleton_moment {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u)
    (hC : Ind G C) :
    ∑ I ∈ singletonStates G u x, 2 ^ ((free G C (I.erase u)).erase x).card =
      (targets G C u x).card := by
  classical
  have hn : ∀ T ∈ sources G C u x, u ∉ T := by
    intro T ht
    exact (Finset.mem_filter.mp ht).2.2.1
  rw [palm_exact G C u x hx hCu hC, singleton_image G C u x hx hCu, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T ht
    simp [hn T ht]
  · intro A hA B hB hab
    simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase u) hab

end BookPalm
```
