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
    have hd := (((hasDerivAt_id p).const_sub 1).fun_mul hd₀).fun_add
      ((hasDerivAt_id p).fun_mul hd₁)
    rw [hsplit]
    refine ⟨_, hd, ?_⟩
    rw [sampleMean_insert hv, sampleMean_deletion_insert hv]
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

theorem mem_essentialOn {S : Finset V} {v : V} :
    v ∈ essentialOn G S ↔
      v ∈ S ∧ ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I := by
  classical
  simp only [essentialOn, Finset.mem_filter]

theorem rankOn_erase_indicator [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    (rankOn G S : ℝ) - (rankOn G (S.erase v) : ℝ) =
      if v ∈ essentialOn G S then 1 else 0 := by
  classical
  obtain ⟨I, hI, hcard⟩ := rankOn_attained G S
  obtain ⟨hIS, hind⟩ := (mem_indepCandidates G).mp hI
  have hle := rankOn_mono G (Finset.erase_subset v S)
  by_cases h : v ∈ essentialOn G S
  · rw [if_pos h]
    have hall := ((mem_essentialOn G).mp h).2
    have hvI := hall I hI hcard
    have hE : I.erase v ∈ indepCandidates G (S.erase v) := by
      apply (mem_indepCandidates G).mpr
      exact ⟨Finset.erase_subset_erase v hIS,
        fun _ ha _ hb hab => hind (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab⟩
    have hlow := card_le_rankOn G hE
    rw [Finset.card_erase_of_mem hvI, hcard] at hlow
    have hne : rankOn G (S.erase v) ≠ rankOn G S := by
      intro he
      obtain ⟨J, hJ, hJc⟩ := rankOn_attained G (S.erase v)
      obtain ⟨hJS, hJi⟩ := (mem_indepCandidates G).mp hJ
      have hJS' : J ∈ indepCandidates G S :=
        (mem_indepCandidates G).mpr ⟨hJS.trans (Finset.erase_subset _ _), hJi⟩
      exact Finset.notMem_erase v S (hJS (hall J hJS' (hJc.trans he)))
    have he : rankOn G S = rankOn G (S.erase v) + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h]
    have hex : ¬ ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I :=
      fun hall => h ((mem_essentialOn G).mpr ⟨hv, hall⟩)
    push_neg at hex
    obtain ⟨J, hJ, hJc, hvJ⟩ := hex
    obtain ⟨hJS, hJi⟩ := (mem_indepCandidates G).mp hJ
    have hJE : J ∈ indepCandidates G (S.erase v) :=
      (mem_indepCandidates G).mpr ⟨fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => hvJ (he ▸ hx), hJS hx⟩, hJi⟩
    have hge := card_le_rankOn G hJE
    rw [hJc] at hge
    rw [le_antisymm hge hle, sub_self]

theorem deletionSum_rankOn [DecidableEq V] (S : Finset V) :
    deletionSum (fun T => (rankOn G T : ℝ)) S = ((essentialOn G S).card : ℝ) := by
  classical
  have he : S.filter (fun v => v ∈ essentialOn G S) = essentialOn G S := by
    ext v
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨((mem_essentialOn G).mp h).1, h⟩⟩
  calc
    _ = ∑ v ∈ S, (if v ∈ essentialOn G S then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun v hv => rankOn_erase_indicator G hv)
    _ = _ := by rw [Finset.sum_boole, he]

theorem essential_derivative_identity (W : Finset V) (p : ℝ) :
    p * deriv (sampleMean W (fun S => (rankOn G S : ℝ))) p =
      sampleMean W (fun S => ((essentialOn G S).card : ℝ)) p := by
  classical
  rw [sampleMean_derivative_identity]
  exact congrArg (fun f => sampleMean W f p) (funext (deletionSum_rankOn G))

end
```
