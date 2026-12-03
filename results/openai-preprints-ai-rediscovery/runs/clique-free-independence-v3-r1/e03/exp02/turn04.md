```lean
noncomputable def coreClosed {V : Type} (G : SimpleGraph V)
    (A I : Finset V) : Finset V := by
  classical
  exact A.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj y x

theorem mem_coreClosed {V : Type} {G : SimpleGraph V} {A I : Finset V} {x : V} :
    x ∈ coreClosed G A I ↔ x ∈ A ∧ (x ∈ I ∨ ∃ y ∈ I, G.Adj y x) := by
  classical
  simp [coreClosed]

noncomputable def faceExtensions {V : Type} (G : SimpleGraph V)
    (U F : Finset V) : Finset V := by
  classical
  exact U.filter fun x => ∀ a ∈ F, G.Adj a x

theorem mem_faceExtensions {V : Type} {G : SimpleGraph V} {U F : Finset V} {x : V} :
    x ∈ faceExtensions G U F ↔ x ∈ U ∧ ∀ a ∈ F, G.Adj a x := by
  classical
  simp [faceExtensions]

theorem faceExtensions_indep {V : Type} (G : SimpleGraph V) {t : ℕ}
    (hfree : G.CliqueFree (t + 2)) {F : Finset V} (hF : G.IsNClique t F)
    (U : Finset V) : G.IsIndepSet (faceExtensions G U F : Set V) := by
  classical
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy ha
  have hx' := (mem_faceExtensions.mp hx).2
  have hy' := (mem_faceExtensions.mp hy).2
  have hxF : x ∉ F := fun h => (hx' x h).ne rfl
  have hyF : y ∉ F := fun h => (hy' y h).ne rfl
  obtain ⟨hcl, hcard⟩ := hF
  apply hfree (insert y (insert x F))
  constructor
  · simp only [Finset.coe_insert]
    apply SimpleGraph.isClique_insert.mpr
    constructor
    · exact SimpleGraph.isClique_insert.mpr ⟨hcl, fun b hb _ => (hx' b hb).symm⟩
    · intro a ha' _
      rcases ha' with heq | hm
      · subst a
        exact ha.symm
      · exact (hy' a hm).symm
  · simp [hxF, hyF, Ne.symm hxy, hcard]

theorem coreClosed_mono {V : Type} {G : SimpleGraph V} {U I J : Finset V}
    (hIJ : I ⊆ J) : coreClosed G U I ⊆ coreClosed G U J := by
  intro x hx
  obtain ⟨hu, hi | ⟨a, ha, hadj⟩⟩ := mem_coreClosed.mp hx
  · exact mem_coreClosed.mpr ⟨hu, Or.inl (hIJ hi)⟩
  · exact mem_coreClosed.mpr ⟨hu, Or.inr ⟨a, hIJ ha, hadj⟩⟩

theorem expanding_face_two_step {V : Type} (G : SimpleGraph V) {U F : Finset V}
    {v : V} {t : ℕ} {L : ℝ}
    (hexp : ∀ J : Finset V, J ⊆ U → J.Nonempty → G.IsIndepSet (J : Set V) →
      L * J.card < (coreClosed G U J).card)
    (hfree : G.CliqueFree (t + 2)) (hF : G.IsNClique t F) (hv : v ∈ F)
    (hne : (faceExtensions G U F).Nonempty) :
    L * (faceExtensions G U F).card <
      (coreClosed G U (coreClosed G U {v})).card := by
  classical
  have hU : faceExtensions G U F ⊆ U := fun _ hx => (mem_faceExtensions.mp hx).1
  have hN : faceExtensions G U F ⊆ coreClosed G U {v} := by
    intro x hx
    exact mem_coreClosed.mpr ⟨hU hx, Or.inr ⟨v, by simp, (mem_faceExtensions.mp hx).2 v hv⟩⟩
  exact (hexp _ hU hne (faceExtensions_indep G hfree hF U)).trans_le
    (by exact_mod_cast Finset.card_le_card (coreClosed_mono (G := G) (U := U) hN))

noncomputable def linkCliques {V : Type} (G : SimpleGraph V) (U : Finset V)
    (v : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact ((faceExtensions G U {v}).powersetCard k).filter fun (S : Finset V) =>
    G.IsClique (S : Set V)

theorem mem_linkCliques {V : Type} {G : SimpleGraph V} {U S : Finset V} {v : V} {k : ℕ} :
    S ∈ linkCliques G U v k ↔ S ⊆ faceExtensions G U {v} ∧ S.card = k ∧
      G.IsClique (S : Set V) := by
  classical
  simp only [linkCliques, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

theorem rooted_face_clique {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} {v : V} {k : ℕ} (hS : S ∈ linkCliques G U v k) :
    G.IsNClique (k + 1) (insert v S) := by
  classical
  obtain ⟨hN, hcard, hcl⟩ := mem_linkCliques.mp hS
  have ha (x : V) (hx : x ∈ S) : G.Adj v x :=
    (mem_faceExtensions.mp (hN hx)).2 _ (Finset.mem_singleton_self _)
  have hv : v ∉ S := fun h => (ha v h).ne rfl
  constructor
  · rw [Finset.coe_insert]
    exact SimpleGraph.isClique_insert.mpr ⟨hcl, fun x hx _ => ha x hx⟩
  · simp [hv, hcard]

#check Finset.card_bij'
#check Finset.card_sigma
#check Finset.mem_sigma
#check Finset.card_erase_of_mem
#check Finset.erase_insert
#check Finset.insert_erase
#check SimpleGraph.IsClique.mono
#check Finset.sum_const_nat
```
