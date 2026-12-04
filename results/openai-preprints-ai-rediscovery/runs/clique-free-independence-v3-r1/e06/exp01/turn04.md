```lean
noncomputable def sampleMean {V : Type*} (W : Finset V) (f : Finset V → ℝ)
    (p : ℝ) : ℝ :=
  ∑ S ∈ W.powerset, p ^ S.card * (1-p) ^ (W.card - S.card) * f S

theorem sampleMean_insert {V : Type*} [DecidableEq V] {W : Finset V} {v : V}
    (hv : v ∉ W) (f : Finset V → ℝ) (p : ℝ) :
    sampleMean (insert v W) f p =
      (1-p) * sampleMean W f p + p * sampleMean W (fun S => f (insert v S)) p := by
  unfold sampleMean
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_insert_of_notMem hv, show W.card+1-S.card = W.card-S.card+1 by omega,
      pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvS,
      Nat.add_sub_add_right, pow_succ]
    ring

noncomputable def deletionSum {V : Type*} [DecidableEq V] (f : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ v ∈ S, (f S - f (S.erase v))

theorem deletionSum_insert {V : Type*} [DecidableEq V] {S : Finset V} {v : V}
    (hv : v ∉ S) (f : Finset V → ℝ) :
    deletionSum f (insert v S) =
      f (insert v S) - f S + deletionSum (fun T => f (insert v T)) S := by
  unfold deletionSum
  rw [Finset.sum_insert hv, Finset.erase_insert hv]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  rw [Finset.erase_insert_of_ne huv.symm]

theorem sampleMean_deletion_insert {V : Type*} [DecidableEq V] {W : Finset V} {v : V}
    (hv : v ∉ W) (f : Finset V → ℝ) (p : ℝ) :
    sampleMean W (fun S => deletionSum f (insert v S)) p =
      sampleMean W (fun S => f (insert v S)) p - sampleMean W f p +
      sampleMean W (deletionSum (fun T => f (insert v T))) p := by
  unfold sampleMean
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
  dsimp only
  rw [deletionSum_insert hvS]
  ring

theorem sampleMean_derivative_witness {V : Type*} [DecidableEq V] (W : Finset V)
    (f : Finset V → ℝ) (p : ℝ) :
    ∃ d : ℝ, HasDerivAt (sampleMean W f) d p ∧
      p * d = sampleMean W (deletionSum f) p := by
  induction W using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · have h : sampleMean (∅ : Finset V) f = fun _ => f ∅ := by
        funext q
        simp [sampleMean]
      rw [h]
      exact hasDerivAt_const _ _
    · simp [sampleMean, deletionSum]
  | @insert v W hv ih =>
    obtain ⟨d₀, hd₀, he₀⟩ := ih f
    obtain ⟨d₁, hd₁, he₁⟩ := ih (fun S => f (insert v S))
    have hsplit : sampleMean (insert v W) f =
        fun q => (1-q) * sampleMean W f q +
          q * sampleMean W (fun S => f (insert v S)) q :=
      funext (sampleMean_insert hv f)
    refine ⟨_, ?_, ?_⟩
    · rw [hsplit]
      exact (((hasDerivAt_id p).const_sub 1).fun_mul hd₀).fun_add
        ((hasDerivAt_id p).fun_mul hd₁)
    · rw [sampleMean_insert hv, sampleMean_deletion_insert hv]
      dsimp only [id_eq]
      linear_combination (1-p) * he₀ + p * he₁

theorem sampleMean_derivative_identity {V : Type*} [DecidableEq V] (W : Finset V)
    (f : Finset V → ℝ) (p : ℝ) :
    p * deriv (sampleMean W f) p = sampleMean W (deletionSum f) p := by
  obtain ⟨d, hd, he⟩ := sampleMean_derivative_witness W f p
  rwa [hd.deriv]

section
variable {V : Type*} (G : SimpleGraph V)

noncomputable def indepCandidates (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (fun I => G.IsIndepSet (I : Set V))

theorem mem_indepCandidates {S I : Finset V} :
    I ∈ indepCandidates G S ↔ I ⊆ S ∧ G.IsIndepSet (I : Set V) := by
  classical
  simp [indepCandidates]

noncomputable def rankOn (S : Finset V) : ℕ :=
  (indepCandidates G S).sup Finset.card

theorem card_le_rankOn {S I : Finset V} (hI : I ∈ indepCandidates G S) :
    I.card ≤ rankOn G S :=
  Finset.le_sup (f := Finset.card) hI

theorem rankOn_attained (S : Finset V) :
    ∃ I ∈ indepCandidates G S, I.card = rankOn G S := by
  classical
  have hne : (indepCandidates G S).Nonempty :=
    ⟨∅, (mem_indepCandidates G).mpr ⟨Finset.empty_subset _, by simp⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, hI, le_antisymm (card_le_rankOn G hI) (Finset.sup_le hmax)⟩

theorem rankOn_mono {S T : Finset V} (h : S ⊆ T) :
    rankOn G S ≤ rankOn G T := by
  obtain ⟨I, hI, he⟩ := rankOn_attained G S
  obtain ⟨hIS, hind⟩ := (mem_indepCandidates G).mp hI
  rw [← he]
  exact card_le_rankOn G ((mem_indepCandidates G).mpr ⟨hIS.trans h, hind⟩)

noncomputable def essentialOn (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun v => ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I)

end
```
