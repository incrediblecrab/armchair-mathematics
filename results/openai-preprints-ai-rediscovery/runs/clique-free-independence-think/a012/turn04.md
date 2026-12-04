```lean
noncomputable def spineConfigs {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    Finset (Finset V) := by
  classical
  exact W.powerset.filter (fun S => ∀ y ∈ S, ∀ z ∈ S, ¬ G.Adj y z)

/-- Take `W` outside an occupied page's closed neighborhood and `B` to be
the possible mates of endpoint `u`. The mate distribution `π` need not be
uniform. If singleton-page configurations have relative frequency `δ`, then
the fraction of configurations with blocker score at least `τ` is at most
`sqrt δ / τ`. In particular, if there are at most `k` other blockers and
each meets mates of mass at least `1/q`, the score is at least `(4*q)⁻¹^k`. -/
theorem occupied_page_spine_overlap_tail
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : G.CliqueFree 4) (u : V) (W B : Finset V)
    (hB : B.Nonempty) (hub : ∀ b ∈ B, G.Adj u b)
    (π : V → ℝ) (hp : ∀ b ∈ B, 0 ≤ π b) (hmass : ∑ b ∈ B, π b = 1)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let H := W.filter (G.Adj u)
    let w := fun y : V => (∑ b ∈ B, if G.Adj b y then π b else 0) / 4
    let score := fun S : Finset V => ∏ y ∈ S ∩ H, w y
    (τ * (((spineConfigs G W).filter (fun S => τ ≤ score S)).card : ℝ)) ^ 2 ≤
      ((spineConfigs G (W \ H)).card : ℝ) * ((spineConfigs G W).card : ℝ) := by
  classical
  let H := W.filter (G.Adj u)
  let w := fun y : V => (∑ b ∈ B, if G.Adj b y then π b else 0) / 4
  let score := fun S : Finset V => ∏ y ∈ S ∩ H, w y
  have hw (y : V) : 0 ≤ w y := by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun b hb => by
      split <;> first | exact hp b hb | exact le_rfl
  have mem {S A : Finset V} : S ∈ spineConfigs G A ↔
      S ⊆ A ∧ ∀ y ∈ S, ∀ z ∈ S, ¬ G.Adj y z := by
    simp only [spineConfigs, Finset.mem_filter, Finset.mem_powerset]
  have noFour {b y z : V} (hub' : G.Adj u b) (huy : G.Adj u y) (huz : G.Adj u z)
      (hby : G.Adj b y) (hbz : G.Adj b z) : ¬ G.Adj y z := by
    intro hyz
    let T : Finset V := {u, b, y, z}
    have hn : G.IsNClique 4 T := by
      constructor
      · intro i hi j hj hij
        change i ∈ T at hi
        change j ∈ T at hj
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with e | e | e | e <;> subst i <;>
          rcases hj with e | e | e | e <;> subst j <;>
          first | exact (hij rfl).elim | assumption | exact G.symm (by assumption)
      · simp [T, hub'.ne, huy.ne, huz.ne, hby.ne, hbz.ne, hyz.ne]
    exact h4 T hn
  have cap (A : Finset V) (hA : A ⊆ H) :
      ∃ J ∈ spineConfigs G A, 4 * (∑ y ∈ A, w y) ≤ (J.card : ℝ) := by
    let J := fun b : V => A.filter (G.Adj b)
    obtain ⟨b, hb, hbest⟩ := Finset.exists_max_image B (fun j => (J j).card) hB
    refine ⟨J b, mem.mpr ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro y hy z hz
      obtain ⟨hyA, hby⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzA, hbz⟩ := Finset.mem_filter.mp hz
      exact noFour (hub b hb) (Finset.mem_filter.mp (hA hyA)).2
        (Finset.mem_filter.mp (hA hzA)).2 hby hbz
    · calc
        4 * (∑ y ∈ A, w y) = ∑ y ∈ A, ∑ j ∈ B, if G.Adj j y then π j else 0 := by
          dsimp only [w]
          rw [← Finset.sum_div]
          ring
        _ = ∑ j ∈ B, ∑ y ∈ A, if G.Adj j y then π j else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ j ∈ B, ((J j).card : ℝ) * π j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter]
          simp [J]
        _ ≤ ∑ j ∈ B, ((J b).card : ℝ) * π j := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_right _ (hp j hj)
          exact_mod_cast hbest j hj
        _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  let A (R : Finset V) := H.filter (fun y => ∀ z ∈ R, ¬ G.Adj z y)
  have assemble (S : Finset V) : (S \ H) ∪ (S ∩ H) = S := by
    ext y
    by_cases h : y ∈ H <;> simp [h]
  have splitWeight (f : Finset V → ℝ) :
      (∑ S ∈ spineConfigs G W, f (S ∩ H)) =
        ∑ R ∈ spineConfigs G (W \ H), ∑ T ∈ spineConfigs G (A R), f T := by
    calc
      _ = ∑ p ∈ (spineConfigs G (W \ H)).sigma (fun R => spineConfigs G (A R)),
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
            · intro v hv y hy
              exact hi v (Finset.mem_sdiff.mp hv).1 y (Finset.mem_sdiff.mp hy).1
          · apply mem.mpr
            constructor
            · intro v hv
              obtain ⟨hvS, hvH⟩ := Finset.mem_inter.mp hv
              exact Finset.mem_filter.mpr ⟨hvH, fun y hy =>
                hi y (Finset.mem_sdiff.mp hy).1 v hvS⟩
            · intro v hv y hy
              exact hi v (Finset.mem_inter.mp hv).1 y (Finset.mem_inter.mp hy).1
        · intro S _ T _ he
          have h := congrArg
            (fun p : Sigma (fun _ : Finset V => Finset V) => p.1 ∪ p.2) he
          simpa only [assemble] using h
        · rintro ⟨R, T⟩ hp'
          obtain ⟨hR, hT⟩ := Finset.mem_sigma.mp hp'
          obtain ⟨hrs, hri⟩ := mem.mp hR
          obtain ⟨hts, hti⟩ := mem.mp hT
          have rout (v) (hv : v ∈ R) : v ∈ W ∧ v ∉ H :=
            Finset.mem_sdiff.mp (hrs hv)
          have tin (v) (hv : v ∈ T) : v ∈ H ∧ ∀ y ∈ R, ¬ G.Adj y v :=
            Finset.mem_filter.mp (hts hv)
          have parts : (R ∪ T) \ H = R ∧ (R ∪ T) ∩ H = T := by
            constructor <;> ext v <;>
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;>
              have hr := rout v <;> have ht := tin v <;> tauto
          refine ⟨R ∪ T, mem.mpr ⟨?_, ?_⟩, ?_⟩
          · intro v hv
            rcases Finset.mem_union.mp hv with hv | hv
            · exact (rout v hv).1
            · exact (Finset.mem_filter.mp (tin v hv).1).1
          · intro v hv y hy
            rcases Finset.mem_union.mp hv with hv | hv <;>
              rcases Finset.mem_union.mp hy with hy | hy
            · exact hri v hv y hy
            · exact (tin y hy).2 v hv
            · exact fun e => (tin v hv).2 y hy e.symm
            · exact hti v hv y hy
          · change (⟨(R ∪ T) \ H, (R ∪ T) ∩ H⟩ :
                Sigma (fun _ : Finset V => Finset V)) = ⟨R, T⟩
            rw [parts.1, parts.2]
        · intro S hS
          rfl
      _ = _ := by rw [Finset.sum_sigma]
  let z (R : Finset V) : ℝ := ∑ T ∈ spineConfigs G (A R), ∏ v ∈ T, w v
  have prodBound (T : Finset V) :
      (∏ v ∈ T, (1 + w v)) ≤ ∏ v ∈ T, Real.exp (w v) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (w v)]) ih
        (Finset.prod_nonneg (fun y _ => by linarith [hw y])) (Real.exp_pos _).le
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_inv] at h
    linarith
  have fiber (R : Finset V) : (z R)^2 ≤ ((spineConfigs G (A R)).card : ℝ) := by
    obtain ⟨J, hJ, hsize⟩ := cap (A R) (fun _ hv => (Finset.mem_filter.mp hv).1)
    obtain ⟨hsub, hInd⟩ := mem.mp hJ
    have hjp : J.powerset ⊆ spineConfigs G (A R) := by
      intro T hT
      have ht := Finset.mem_powerset.mp hT
      exact mem.mpr ⟨ht.trans hsub, fun y hy v hv => hInd y (ht hy) v (ht hv)⟩
    have hcard := Finset.card_le_card hjp
    rw [Finset.card_powerset] at hcard
    have hz : z R ≤ Real.exp (∑ v ∈ A R, w v) := by
      calc
        _ ≤ ∑ T ∈ (A R).powerset, ∏ v ∈ T, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hT => Finset.mem_powerset.mpr (mem.mp hT).1)
            (fun T _ _ => Finset.prod_nonneg (fun v _ => hw v))
        _ = ∏ v ∈ A R, (1 + w v) := by rw [Finset.prod_one_add]
        _ ≤ ∏ v ∈ A R, Real.exp (w v) := prodBound (A R)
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
      _ ≤ _ := by exact_mod_cast hcard
  have moment : (∑ S ∈ spineConfigs G W, score S)^2 ≤
      ((spineConfigs G (W \ H)).card : ℝ) * ((spineConfigs G W).card : ℝ) := by
    have mass := splitWeight (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at mass
    dsimp only [score]
    rw [splitWeight (fun T => ∏ v ∈ T, w v), mass]
    change (∑ R ∈ spineConfigs G (W \ H), z R)^2 ≤ _
    calc
      _ ≤ (∑ _R ∈ spineConfigs G (W \ H), (1 : ℝ)^2) *
            ∑ R ∈ spineConfigs G (W \ H), (z R)^2 := by
        simpa only [one_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq (spineConfigs G (W \ H)) (fun _ => (1 : ℝ)) z
      _ = ((spineConfigs G (W \ H)).card : ℝ) *
            ∑ R ∈ spineConfigs G (W \ H), (z R)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun R _ => fiber R)) (by positivity)
  let E := (spineConfigs G W).filter (fun S => τ ≤ score S)
  have tail : τ * (E.card : ℝ) ≤ ∑ S ∈ spineConfigs G W, score S := by
    calc
      _ = ∑ _S ∈ E, τ := by simp [mul_comm]
      _ ≤ ∑ S ∈ E, score S := Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun S _ _ => Finset.prod_nonneg (fun v _ => hw v))
  exact (pow_le_pow_left₀ (mul_nonneg hτ (Nat.cast_nonneg E.card)) tail 2).trans moment
```
