```lean
noncomputable def overlapConfigs {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    Finset (Finset V) := by
  classical
  exact W.powerset.filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

/-- A weighted deletion bound for actual independent sets, allowing a different
overlap weight at every vertex. The certificate is hereditary: each `A ⊆ H`
must contain an independent set of size at least four times its total weight.
In a K₄-free link, one can obtain such a certificate by averaging independent
common-neighbor slices. Taking `W` outside an occupied page's closed neighborhood
allows the bound to be used under the occupied-page law. -/
theorem weighted_blocker_deletion
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W H : Finset V)
    (hHW : H ⊆ W) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcap : ∀ A ⊆ H, ∃ J ∈ overlapConfigs G A,
      4 * (∑ v ∈ A, w v) ≤ (J.card : ℝ)) :
    (∑ S ∈ overlapConfigs G W, ∏ v ∈ S ∩ H, w v) ^ 2 ≤
      ((overlapConfigs G (W \ H)).card : ℝ) * ((overlapConfigs G W).card : ℝ) := by
  classical
  have mem {S A : Finset V} : S ∈ overlapConfigs G A ↔
      S ⊆ A ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    simp only [overlapConfigs, Finset.mem_filter, Finset.mem_powerset]
  let A (R : Finset V) := H.filter (fun v => ∀ u ∈ R, ¬ G.Adj u v)
  have assemble (S : Finset V) : (S \ H) ∪ (S ∩ H) = S := by
    ext v
    by_cases h : v ∈ H <;> simp [h]
  have splitWeight (f : Finset V → ℝ) :
      (∑ S ∈ overlapConfigs G W, f (S ∩ H)) =
        ∑ R ∈ overlapConfigs G (W \ H), ∑ T ∈ overlapConfigs G (A R), f T := by
    calc
      _ = ∑ p ∈ (overlapConfigs G (W \ H)).sigma (fun R => overlapConfigs G (A R)),
          f p.2 := by
        refine Finset.sum_bij
          (fun S _ => (⟨S \ H, S ∩ H⟩ : Sigma (fun _ : Finset V => Finset V)))
          ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSW, hi⟩ := mem.mp hS
          apply Finset.mem_sigma.mpr
          constructor
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_sdiff.mp hv
              exact Finset.mem_sdiff.mpr ⟨hSW hvS, hvH⟩
            · intro u hu v hv
              exact hi u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_inter.mp hv
              exact Finset.mem_filter.mpr ⟨hvH, fun u hu =>
                hi u (Finset.mem_sdiff.mp hu).1 v hvS⟩
            · intro u hu v hv
              exact hi u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
        · intro S _ T _ he
          have h := congrArg
            (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2) he
          simpa only [assemble] using h
        · rintro ⟨R, T⟩ hp
          obtain ⟨hR, hT⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hrs, hri⟩ := mem.mp hR
          obtain ⟨hts, hti⟩ := mem.mp hT
          have rout (v) (hv : v ∈ R) : v ∈ W ∧ v ∉ H :=
            Finset.mem_sdiff.mp (hrs hv)
          have tin (v) (hv : v ∈ T) : v ∈ H ∧ ∀ u ∈ R, ¬ G.Adj u v :=
            Finset.mem_filter.mp (hts hv)
          have parts : (R ∪ T) \ H = R ∧ (R ∪ T) ∩ H = T := by
            constructor <;> ext v <;>
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;>
              have hr := rout v <;> have ht := tin v <;> tauto
          refine ⟨R ∪ T, mem.mpr ⟨?_, ?_⟩, ?_⟩
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · exact (rout v hv).1
            · exact hHW (tin v hv).1
          · intro u hu v hv
            rcases Finset.mem_union.mp hu with hu | hu <;>
              rcases Finset.mem_union.mp hv with hv | hv
            · exact hri u hu v hv
            · exact (tin v hv).2 u hu
            · exact fun e => (tin u hu).2 v hv e.symm
            · exact hti u hu v hv
          · change (⟨(R ∪ T) \ H, (R ∪ T) ∩ H⟩ :
                Sigma (fun _ : Finset V => Finset V)) = ⟨R, T⟩
            rw [parts.1, parts.2]
        · intro S hS
          rfl
      _ = _ := by first | rw [Finset.sum_sigma] | rw [Finset.sum_sigma']
  let z (R : Finset V) : ℝ := ∑ T ∈ overlapConfigs G (A R), ∏ v ∈ T, w v
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_inv] at h
    linarith
  have fiber (R : Finset V) : (z R)^2 ≤ ((overlapConfigs G (A R)).card : ℝ) := by
    obtain ⟨J, hJ, hsize⟩ := hcap (A R) (fun _ hv => (Finset.mem_filter.mp hv).1)
    obtain ⟨hsub, hInd⟩ := mem.mp hJ
    have hjp : J.powerset ⊆ overlapConfigs G (A R) := by
      intro T hT
      have ht := Finset.mem_powerset.mp hT
      exact mem.mpr ⟨ht.trans hsub, fun u hu v hv => hInd u (ht hu) v (ht hv)⟩
    have hc := Finset.card_le_card hjp
    rw [Finset.card_powerset] at hc
    have hz : z R ≤ Real.exp (∑ v ∈ A R, w v) := by
      calc
        _ ≤ ∑ T ∈ (A R).powerset, ∏ v ∈ T, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hT => Finset.mem_powerset.mpr (mem.mp hT).1)
            (fun T _ _ => Finset.prod_nonneg (fun v _ => hw v))
        _ = ∏ v ∈ A R, (1 + w v) := by rw [Finset.prod_one_add]
        _ ≤ ∏ v ∈ A R, Real.exp (w v) :=
          Finset.prod_le_prod (fun v _ => by linarith [hw v])
            (fun v _ => by simpa only [add_comm] using Real.add_one_le_exp (w v))
        _ = _ := by rw [Real.exp_sum]
    have hz0 : 0 ≤ z R :=
      Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun v _ => hw v))
    calc
      (z R)^2 ≤ (Real.exp (∑ v ∈ A R, w v))^2 := pow_le_pow_left₀ hz0 hz _
      _ = Real.exp ((∑ v ∈ A R, w v) + ∑ v ∈ A R, w v) := by
        rw [Real.exp_add, pow_two]
      _ ≤ Real.exp ((J.card : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) J.card)
        linarith
      _ = (2 : ℝ)^J.card := by rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ _ := by exact_mod_cast hc
  have mass := splitWeight (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at mass
  rw [splitWeight (fun T => ∏ v ∈ T, w v), mass]
  change (∑ R ∈ overlapConfigs G (W \ H), z R)^2 ≤ _
  calc
    _ ≤ (∑ _R ∈ overlapConfigs G (W \ H), (1 : ℝ)^2) *
          ∑ R ∈ overlapConfigs G (W \ H), (z R)^2 := by
      simpa only [one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq (overlapConfigs G (W \ H)) (fun _ => (1 : ℝ)) z
    _ = ((overlapConfigs G (W \ H)).card : ℝ) *
          ∑ R ∈ overlapConfigs G (W \ H), (z R)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun R _ => fiber R)) (by positivity)
```
