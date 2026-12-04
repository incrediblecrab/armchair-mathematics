```lean
namespace BookPalm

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

noncomputable def singletonStates {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun I : Finset V =>
    Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (u x : V)

theorem mem_free (T : Finset V) (y : V) :
    y ∈ free G C T ↔ y ∈ C ∧ ∀ z ∈ T, ¬ G.Adj y z := by classical simp [free]

theorem mem_sources (T : Finset V) : T ∈ sources G C u x ↔
    Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
      (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T := by classical simp [sources]

theorem mem_targets (J : Finset V) : J ∈ targets G C u x ↔
    Ind G J ∧ x ∈ J ∧ ∀ z ∈ J \ C, ¬ G.Adj u z := by classical simp [targets]

theorem mem_singletons (I : Finset V) : I ∈ singletonStates G u x ↔
    Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u := by classical simp [singletonStates]

theorem singleton_image (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) :
    singletonStates G u x = (sources G C u x).image (insert u) := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hI,hu,hone⟩ := (mem_singletons G u x I).mp h
    refine Finset.mem_image.mpr ⟨I.erase u, (mem_sources G C u x _).mpr ?_, Finset.insert_erase hu⟩
    refine ⟨fun y hy z hz => hI y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2,
      Finset.notMem_erase _ _, ?_, fun z hz => hI u hu z (Finset.mem_erase.mp hz).2,
      (mem_free G C _ x).mpr ⟨hx, ?_⟩⟩
    · exact Finset.disjoint_left.mpr fun y hy hyC =>
        hI y (Finset.mem_erase.mp hy).2 u hu (hCu y hyC)
    · exact fun z hz hAdj => (Finset.mem_erase.mp hz).1 (hone z (Finset.mem_erase.mp hz).2 hAdj)
  · intro h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,_,_,hu,hx'⟩ := (mem_sources G C u x _).mp hT
    have hfree := ((mem_free G C _ x).mp hx').2
    apply (mem_singletons G u x _).mpr
    refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with ey | hyt <;>
        rcases Finset.mem_insert.mp hz with ez | hzt
      · simp [ey,ez]
      · simpa only [ey] using hu z hzt
      · rw [ez]
        exact fun h => hu y hyt h.symm
      · exact hi y hyt z hzt
    · intro z hz ha
      exact (Finset.mem_insert.mp hz).resolve_right (fun ht => hfree z ht ha)

theorem palm_exact (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) (hC : Ind G C) :
    (targets G C u x).card =
      ∑ T ∈ sources G C u x, 2 ^ ((free G C T).erase x).card := by
  classical
  let S := (sources G C u x).sigma (fun T => ((free G C T).erase x).powerset)
  let f (p : Sigma (fun _ : Finset V => Finset V)) := p.1 ∪ insert x p.2
  let g (J : Finset V) : Sigma (fun _ : Finset V => Finset V) :=
    ⟨J \ C, (J ∩ C).erase x⟩
  have inv : ∀ p ∈ S, g (f p) = p := by
    rintro ⟨T,K⟩ hp
    obtain ⟨ht,hk⟩ := Finset.mem_sigma.mp hp
    have hks := Finset.mem_powerset.mp hk
    have hkC : ∀ y ∈ K, y ∈ C := fun y hy =>
      ((mem_free G C T y).mp (Finset.mem_erase.mp (hks hy)).2).1
    have hkx : x ∉ K := fun h => (Finset.mem_erase.mp (hks h)).1 rfl
    have htC : ∀ y ∈ T, y ∉ C := fun _ hy =>
      Finset.disjoint_left.mp ((mem_sources G C u x T).mp ht).2.2.1 hy
    have h1 : (T ∪ insert x K) \ C = T := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
      grind
    have h2 : ((T ∪ insert x K) ∩ C).erase x = K := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      grind
    change (⟨(T ∪ insert x K) \ C, ((T ∪ insert x K) ∩ C).erase x⟩ :
      Sigma (fun _ : Finset V => Finset V)) = ⟨T,K⟩
    rw [h1,h2]
  have eqn : targets G C u x = S.image f := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hI, hxJ, huv⟩ := (mem_targets G C u x _).mp hJ
      let T := J \ C
      let K := (J ∩ C).erase x
      have hTJ : T ⊆ J := fun _ hz => (Finset.mem_sdiff.mp hz).1
      have hT : T ∈ sources G C u x := by
        apply (mem_sources G C u x T).mpr
        refine ⟨fun y hy z hz => hI y (hTJ hy) z (hTJ hz),
          fun hu => hI x hxJ u (hTJ hu) (hCu x hx),
          Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp hz).2),
          huv, (mem_free G C T x).mpr ⟨hx, fun z hz => hI x hxJ z (hTJ hz)⟩⟩
      have hK : K ⊆ (free G C T).erase x := by
        intro y hy
        obtain ⟨hne, hcap⟩ := Finset.mem_erase.mp hy
        obtain ⟨hyJ, hyC⟩ := Finset.mem_inter.mp hcap
        exact Finset.mem_erase.mpr ⟨hne, (mem_free G C T y).mpr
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
      obtain ⟨hT, _, _, hu, hxf⟩ := (mem_sources G C u x T).mp ht
      have hf : insert x K ⊆ free G C T := Finset.insert_subset_iff.mpr
        ⟨hxf, fun y hy => (Finset.mem_erase.mp (Finset.mem_powerset.mp hk hy)).2⟩
      have hc : ∀ y ∈ insert x K, y ∈ C := fun y hy => ((mem_free G C T y).mp (hf hy)).1
      have hcross : ∀ y ∈ insert x K, ∀ z ∈ T, ¬ G.Adj y z :=
        fun y hy => ((mem_free G C T y).mp (hf hy)).2
      apply (mem_targets G C u x _).mpr
      change Ind G (T ∪ insert x K) ∧ x ∈ T ∪ insert x K ∧ _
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
  rw [eqn, Finset.card_image_of_injOn]
  · simp [S, Finset.card_sigma]
  · intro p hp q hq hpq
    exact (inv p hp).symm.trans ((congrArg g hpq).trans (inv q hq))

theorem singleton_moment (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) (hC : Ind G C) :
    ∑ I ∈ singletonStates G u x, 2 ^ ((free G C (I.erase u)).erase x).card =
      (targets G C u x).card := by
  classical
  have hn : ∀ T ∈ sources G C u x, u ∉ T := fun T ht => ((mem_sources G C u x T).mp ht).2.1
  rw [palm_exact G C u x hx hCu hC, singleton_image G C u x hx hCu, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T ht
    simp [hn T ht]
  · intro A hA B hB hab
    simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase u) hab

end
end BookPalm
```
