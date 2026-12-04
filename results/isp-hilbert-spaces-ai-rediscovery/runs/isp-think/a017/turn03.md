```lean
open scoped ENNReal in
set_option maxHeartbeats 1500000 in
theorem hilbert_core_for_countably_many_contractions
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : X →L[ℂ] E) (F : ℕ → X →L[ℂ] X)
    (hF : ∀ i x, ‖F i x‖ ≤ ‖x‖) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (J : X →L[ℂ] H), DenseRange J ∧ (∀ x, ‖U x‖ ≤ ‖J x‖) ∧
      ∀ i x, ‖J (F i x)‖ ≤ (2 : ℝ) ^ (i + 1) * ‖J x‖ := by
  classical
  let enc : List ℕ → ℕ := List.foldr (fun i k => 2 ^ i * (2 * k + 1)) 0
  have enc_pos (i : ℕ) (w : List ℕ) : 0 < enc (i :: w) := by
    change 0 < 2 ^ i * (2 * enc w + 1)
    positivity
  have parts (i j k l : ℕ) (h : 2 ^ i * (2*k+1) = 2 ^ j * (2*l+1)) :
      i = j ∧ k = l := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
      | succ j =>
        have he : 2*k+1 = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
    | succ i ih =>
      cases j with
      | zero =>
        have he : 2*(2^i*(2*k+1)) = 2*l+1 := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
      | succ j =>
        have he : 2*(2^i*(2*k+1)) = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        obtain ⟨hij, hkl⟩ := ih j (by omega)
        exact ⟨congrArg Nat.succ hij, hkl⟩
  have henc : Function.Injective enc := by
    intro u
    induction u with
    | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons j v => exact ((enc_pos j v).ne' h.symm).elim
    | cons i u ih =>
      intro v h
      cases v with
      | nil => exact ((enc_pos i u).ne' h).elim
      | cons j v =>
        obtain ⟨hij, huv⟩ := parts i j (enc u) (enc v) h
        rw [hij, ih huv]

  let r (i : ℕ) : ℝ := 2 ^ (i + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  let col : List ℕ → X →L[ℂ] E :=
    List.foldr (fun i B => (r i : ℂ)⁻¹ • B.comp (F i)) U
  have step (i : ℕ) (w : List ℕ) (x : X) :
      ‖col (i :: w) x‖ = (r i)⁻¹ * ‖col w (F i x)‖ := by
    change ‖(r i : ℂ)⁻¹ • col w (F i x)‖ = _
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
  have bound (w : List ℕ) (x : X) :
      ((enc w : ℝ) + 1) * ‖col w x‖ ≤ ‖U‖ * ‖x‖ := by
    induction w generalizing x with
    | nil => simpa [enc, col] using U.le_opNorm x
    | cons i w ih =>
      have he : (enc (i :: w) : ℝ) + 1 ≤ r i * ((enc w : ℝ) + 1) := by
        change ((2 ^ i * (2 * enc w + 1) : ℕ) : ℝ) + 1 ≤
          2 ^ (i+1) * ((enc w : ℝ) + 1)
        push_cast
        rw [pow_succ]
        nlinarith [show (1 : ℝ) ≤ 2 ^ i from one_le_pow₀ (by norm_num)]
      calc
        _ ≤ (r i * ((enc w : ℝ) + 1)) * ‖col (i :: w) x‖ :=
          mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ = ((enc w : ℝ) + 1) * ‖col w (F i x)‖ := by
          rw [step]
          field_simp [(hr i).ne']
        _ ≤ ‖U‖ * ‖F i x‖ := ih _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hF i x) (norm_nonneg _)

  let wt (w : List ℕ) : ℝ := 1 / ((enc w : ℝ) + 1)
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    have htwo : 1 < (2 : ℕ) := by decide
    first
    | exact Real.summable_one_div_nat_pow.mpr htwo
    | exact summable_one_div_nat_pow.mpr htwo
    | exact?
  have hshift : Summable (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hseries
  have hwt : Summable (fun w : List ℕ => wt w ^ 2) := by
    simpa [wt, one_div, inv_pow, Function.comp_def] using hshift.comp_injective henc
  have major (x : X) (w : List ℕ) :
      ‖col w x‖ ^ 2 ≤ wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show wt w * (‖U‖ * ‖x‖) = (‖U‖ * ‖x‖) / ((enc w : ℝ) + 1) by
      dsimp [wt]; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm ‖col w x‖] using bound w x
  have hsum (x : X) : Summable (fun w : List ℕ => ‖col w x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (major x) (hwt.mul_right _)

  let V := lp (fun _ : List ℕ => E) 2
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem (x : X) : Memℓp (fun w : List ℕ => col w x) 2 := by
    first
    | simpa [Memℓp, Real.rpow_two] using hsum x
    | apply (memℓp_gen_iff hp).2
      simpa only [htwo, Real.rpow_two] using hsum x
    | have h : Summable (fun w : List ℕ => ‖col w x‖ ^ (2 : ℝ≥0∞).toReal) := by
        simpa only [htwo, Real.rpow_two] using hsum x
      exact?
  let L : X →ₗ[ℂ] V :=
    { toFun := fun x => ⟨fun w => col w x, hmem x⟩
      map_add' := fun x y => Subtype.ext (funext fun w => (col w).map_add x y)
      map_smul' := fun a x => Subtype.ext (funext fun w => (col w).map_smul a x) }
  have energy (x : X) : ‖L x‖ ^ 2 = ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
    let v : lp (fun _ : List ℕ => E) 2 := L x
    have hcoord (w : List ℕ) : v w = col w x := rfl
    have he : ‖v‖ ^ (2 : ℝ≥0∞).toReal = ∑' w, ‖v w‖ ^ (2 : ℝ≥0∞).toReal := by
      first | apply lp.norm_rpow_eq_tsum <;> norm_num | exact?
    calc
      ‖L x‖ ^ 2 = ‖v‖ ^ 2 := rfl
      _ = ∑' w : List ℕ, ‖v w‖ ^ 2 := by simpa only [htwo, Real.rpow_two] using he
      _ = _ := tsum_congr fun w => congrArg (fun y : E => ‖y‖ ^ (2 : ℕ)) (hcoord w)

  let C := Real.sqrt (∑' w : List ℕ, wt w ^ 2) * ‖U‖
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [energy]
    calc
      _ ≤ ∑' w : List ℕ, wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 :=
        (hsum x).tsum_le_tsum (major x) (hwt.mul_right _)
      _ = (C * ‖x‖) ^ 2 := by
        rw [tsum_mul_right]
        simp only [C, mul_pow, Real.sq_sqrt (tsum_nonneg fun w : List ℕ => sq_nonneg (wt w))]
        ring
  have anchor (x : X) : ‖U x‖ ≤ ‖L x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy]
    simpa [col] using (hsum x).sum_le_tsum ({[]} : Finset (List ℕ))
      (fun _ _ => sq_nonneg _)
  have liftBound (i : ℕ) (x : X) : ‖L (F i x)‖ ≤ r i * ‖L x‖ := by
    have inj : Function.Injective (List.cons i : List ℕ → List ℕ) :=
      fun _ _ h => (List.cons.inj h).2
    have hsub : (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) ≤
        ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
      have hs := (hsum x).comp_injective inj
      apply le_of_tendsto hs.hasSum
      apply Filter.Eventually.of_forall
      intro s
      calc
        _ = ∑ v ∈ s.image (List.cons i), ‖col v x‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
          rfl
        _ ≤ _ := (hsum x).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have he (w : List ℕ) :
        ‖col w (F i x)‖ ^ 2 = ‖col (i :: w) x‖ ^ 2 * r i ^ 2 := by
      rw [step]
      field_simp [(hr i).ne']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hr i).le (norm_nonneg _))).mp
    rw [energy, mul_pow, energy]
    calc
      _ = (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) * r i ^ 2 := by
        simp_rw [he]
        rw [tsum_mul_right]
      _ ≤ _ := by
        simpa only [mul_comm (r i ^ 2)] using
          mul_le_mul_of_nonneg_right hsub (sq_nonneg (r i))

  let K := (LinearMap.range L).topologicalClosure
  have hK : IsClosed (K : Set V) := isClosed_closure
  letI : CompleteSpace K := hK.completeSpace_coe
  let L' := L.codRestrict K (fun x => subset_closure
    (show L x ∈ LinearMap.range L from ⟨x, rfl⟩))
  let J : X →L[ℂ] K := L'.mkContinuous C hL
  have hden : DenseRange J := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp
      (show (y : V) ∈ closure (LinearMap.range L : Set V) from y.property) ε hε
    obtain ⟨x, rfl⟩ := hv
    exact ⟨J x, ⟨x, rfl⟩, hdist⟩
  have hc : Continuous J := J.continuous
  letI : TopologicalSpace.SeparableSpace K := by
    first | exact hden.separableSpace hc | exact hc.separableSpace hden | exact?
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, J, hden,
    anchor, liftBound⟩

set_option maxHeartbeats 1000000 in
private theorem factorableLimit_coreTransfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (J : X →L[ℂ] H)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : Function.Injective A) (hAS : ∀ x, A (S x) = S (A x))
    (hJ : DenseRange J) (b d : ℝ)
    (hb : ∀ x, ‖A x‖ ≤ b * ‖J x‖)
    (hd : ∀ x, ‖J (S x)‖ ≤ d * ‖J x‖)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : ℕ → ℂ), ∀ x : X,
      ‖J (A x - ∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x)‖ ≤
        ε * ‖J x‖) :
    ¬ P := by
  classical
  have hJi : Function.Injective J := by
    intro x y h
    apply hA
    apply sub_eq_zero.mp
    have hh : ‖A x - A y‖ ≤ 0 := by
      simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using hb (x - y)
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

  have extendCore {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (F : X →L[ℂ] Y) (a : ℝ) (ha : ∀ x, ‖F x‖ ≤ a * ‖J x‖) :
      ∃ L : H →L[ℂ] Y, ∀ x, L (J x) = F x := by
    let D := LinearMap.range J.toLinearMap
    let e : X ≃ₗ[ℂ] D := LinearEquiv.ofInjective J.toLinearMap hJi
    let l : D →ₗ[ℂ] Y := F.toLinearMap.comp e.symm.toLinearMap
    let f := l.mkContinuous a (fun z => by
      obtain ⟨x, rfl⟩ := e.surjective z
      change ‖F (e.symm (e x))‖ ≤ a * ‖J x‖
      rw [e.symm_apply_apply]
      exact ha x)
    have hden : DenseRange D.subtypeL := by
      have hs : Set.range J ⊆ Set.range D.subtypeL := by
        rintro _ ⟨x, rfl⟩
        exact ⟨e x, rfl⟩
      exact fun y => closure_mono hs (hJ y)
    have hui : IsUniformInducing D.subtypeL := by
      change IsUniformInducing ((↑) : D → H)
      exact (isUniformInducing_iff Subtype.val).mpr rfl
    refine ⟨f.extend D.subtypeL, fun x => ?_⟩
    calc
      f.extend D.subtypeL (D.subtypeL (e x)) = f (e x) := f.extend_eq hden hui _
      _ = F x := by
        change F (e.symm (e x)) = F x
        rw [e.symm_apply_apply]

  obtain ⟨B, hBJ⟩ := extendCore A b hb
  obtain ⟨T, hTJ⟩ := extendCore (J.comp S) d hd
  change ∀ x, T (J x) = J (S x) at hTJ
  have hBT (y : H) : B (T y) = S (B y) := by
    have hs : Set.range J ⊆ {v : H | B (T v) = S (B v)} := by
      rintro _ ⟨x, rfl⟩
      change B (T (J x)) = S (B (J x))
      simp only [hTJ, hBJ, hAS]
    exact closure_minimal hs
      (isClosed_eq (B.continuous.comp T.continuous) (S.continuous.comp B.continuous))
      (hJ y)
  have hiter (k : ℕ) (x : X) :
      ((T : H → H)^[k]) (J x) = J (((S : X → X)^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T : H → H),
        Function.iterate_succ_apply' (S : X → X), ih, hTJ]

  have hmem (z : H) : J (B z) ∈ orbitClosure T z := by
    change J (B z) ∈ closure (orbitSpan T z : Set H)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := ε / (‖z‖ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨m, c, hc⟩ := hp η hη
    let w (v : H) := ∑ k ∈ Finset.range m, c k • ((T : H → H)^[k]) v
    have hw : Continuous w :=
      continuous_finsetSum _ (fun k _ => continuous_const.smul (T.continuous.iterate k))
    have hwJ (x : X) :
        w (J x) = J (∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x) := by
      simp only [w, hiter, map_sum, map_smul]
    have hs : Set.range J ⊆ {v : H | ‖J (B v) - w v‖ ≤ η * ‖v‖} := by
      rintro _ ⟨x, rfl⟩
      change ‖J (B (J x)) - w (J x)‖ ≤ η * ‖J x‖
      rw [hBJ, hwJ, ← map_sub]
      exact hc x
    have herr : ‖J (B z) - w z‖ ≤ η * ‖z‖ := closure_minimal hs
      (isClosed_le ((J.continuous.comp B.continuous).sub hw).norm
        (continuous_const.mul continuous_norm)) (hJ z)
    have hlt : η * ‖z‖ < ε := calc
      η * ‖z‖ < η * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ ε (by positivity : ‖z‖ + 1 ≠ 0)
    have hdist : dist (J (B z)) (w z) < ε := by
      rw [dist_eq_norm]
      exact herr.trans_lt hlt
    have hk (k : ℕ) : ((T : H → H)^[k]) z ∈ orbitSpan T z :=
      Submodule.subset_span ⟨k, rfl⟩
    exact ⟨w z, (orbitSpan T z).sum_mem
      (fun k _ => (orbitSpan T z).smul_mem _ (hk k)), hdist⟩

  have hcyc (z : H) (hz : B z ≠ 0) : orbitClosure T z = ⊤ := by
    let M := orbitClosure T z
    let N := M.comap J.toLinearMap
    have hc : IsClosed (M : Set H) := orbitClosure_closed T z
    have hi : ∀ x ∈ N, S x ∈ N := by
      intro x hx
      change J (S x) ∈ M
      rw [← hTJ]
      exact orbitClosure_invariant T z hx
    rcases hS N (hc.preimage J.continuous) hi with he | he
    · have h : B z ∈ N := hmem z
      rw [he] at h
      exact (hz (by simpa using h)).elim
    · have hs : Set.range J ⊆ (M : Set H) := by
        rintro _ ⟨x, rfl⟩
        change x ∈ N
        rw [he]
        trivial
      exact le_antisymm le_top (fun y _ => closure_minimal hs hc (hJ y))

  let D := LinearMap.ker B.toLinearMap
  haveI : IsClosed (D : Set H) := B.isClosed_ker
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let K : Submodule ℂ H := Dᗮ
  haveI : IsClosed (K : Set H) := D.isClosed_orthogonal
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  have hK0 (z : K) (hz : B z = 0) : z = 0 := by
    have hh := (D.mem_orthogonal _).mp z.property (z : H) (show (z : H) ∈ D from hz)
    exact Subtype.ext (by simpa using hh)
  have hdimK : ¬ FiniteDimensional ℂ K := by
    intro hK
    letI : FiniteDimensional ℂ K := hK
    let L : K →ₗ[ℂ] X := B.toLinearMap.comp K.subtype
    have hsup : D ⊔ Dᗮ = ⊤ := D.isCompl_orthogonal.sup_eq_top
    have hr (x : X) : A x ∈ LinearMap.range L := by
      have hx : J x ∈ D ⊔ Dᗮ := by rw [hsup]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨v, hv⟩, ?_⟩
      change B v = A x
      rw [← hBJ, ← huv, map_add, show B u = 0 from hu, zero_add]
    let L' := A.toLinearMap.codRestrict (LinearMap.range L) hr
    have hi : Function.Injective L' :=
      fun x y h => hA (congrArg Subtype.val h)
    letI : FiniteDimensional ℂ (LinearMap.range L) := inferInstance
    exact hdim (FiniteDimensional.of_injective L' hi)
  have hstar (z : K) : T.adjoint (z : H) ∈ K := by
    apply (D.mem_orthogonal _).mpr
    intro u hu
    rw [T.adjoint_inner_right]
    apply (D.mem_orthogonal _).mp z.property
    change B (T u) = 0
    rw [hBT, show B u = 0 from hu, map_zero]
  let R : K →L[ℂ] K :=
    { toFun := fun z => ⟨T.adjoint z, hstar z⟩
      map_add' := fun u v => Subtype.ext (map_add T.adjoint (u : H) (v : H))
      map_smul' := fun c u => Subtype.ext (map_smul T.adjoint c (u : H))
      cont := by fun_prop }
  intro hP
  obtain ⟨M, hclosed, hbot, htop, hinv⟩ := hP K hdimK R
  haveI : IsClosed (M : Set K) := hclosed
  letI : CompleteSpace M := IsClosed.completeSpace_coe
  have pick (U : Submodule ℂ K) (hu : U ≠ ⊥) : ∃ z ∈ U, z ≠ (0 : K) := by
    by_contra! hh
    apply hu
    exact le_antisymm (fun z hz => by simpa using hh z hz) bot_le
  obtain ⟨z, hz, hz0⟩ := pick Mᗮ (fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨w, hw, hw0⟩ := pick M hbot
  have hc := hcyc (z : H) (fun h => hz0 (hK0 z h))
  have hpow (n : ℕ) : ((R : K → K)^[n]) w ∈ M := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  have hpair (n : ℕ) (x : H) :
      inner ℂ ((((R : K → K)^[n]) w : K) : H) x =
        inner ℂ (w : H) (((T : H → H)^[n]) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (R : K → K), Function.iterate_succ_apply (T : H → H)]
      change inner ℂ (T.adjoint _) x = _
      rw [T.adjoint_inner_left]
      exact ih (T x)
  let f := (InnerProductSpace.toDual ℂ H) (w : H)
  have hf : orbitClosure T (z : H) ≤ LinearMap.ker f.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T (z : H) _ f.isClosed_ker
    intro n
    change inner ℂ (w : H) (((T : H → H)^[n]) (z : H)) = 0
    rw [← hpair]
    exact (M.mem_orthogonal _).mp hz _ (hpow n)
  rw [hc] at hf
  have hh : inner ℂ (w : H) (w : H) = 0 :=
    hf (show (w : H) ∈ (⊤ : Submodule ℂ H) from trivial)
  exact hw0 (Subtype.ext (by simpa using hh))

set_option maxHeartbeats 1200000 in
theorem notP_of_factorable_polynomial_limit
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (U : X →L[ℂ] E) (V : E →L[ℂ] X)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : A ≠ 0) (hVU : ∀ x, A x = V (U x))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (Q : X →L[ℂ] X) (m : ℕ) (c : ℕ → ℂ),
      ‖A - Q‖ ≤ ε ∧ ∀ x, Q x = ∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x) :
    ¬ P := by
  classical
  have hAS (x : X) : A (S x) = S (A x) := by
    let C : Set (X →L[ℂ] X) := {Q | Q (S x) = S (Q x)}
    have hc : IsClosed C :=
      isClosed_eq (ContinuousLinearMap.apply ℂ X (S x)).continuous
        (S.continuous.comp (ContinuousLinearMap.apply ℂ X x).continuous)
    change A ∈ C
    rw [← hc.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨Q, m, c, herr, he⟩ := hp (ε / 2) (half_pos hε)
    refine ⟨Q, ?_, ?_⟩
    · change Q (S x) = S (Q x)
      rw [he (S x), he x]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Function.iterate_succ_apply (S : X → X) k x, Function.iterate_succ_apply']
    · rw [dist_eq_norm]
      exact herr.trans_lt (half_lt_self hε)
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    rcases hS _ A.isClosed_ker (by
      intro x hx
      change A (S x) = 0
      rw [hAS, show A x = 0 from hx, map_zero]) with h | h
    · exact h
    · exfalso
      apply hA
      apply ContinuousLinearMap.ext
      intro x
      have hx : x ∈ LinearMap.ker A.toLinearMap := by rw [h]; trivial
      exact hx
  have hAi : Function.Injective A := LinearMap.ker_eq_bot.mp hker

  let d : ℝ := ‖S‖ + 1
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) * 2 ^ (n + 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose Q m c hnorm heval using (fun n : ℕ => hp (r n)⁻¹ (inv_pos.mpr (hr n)))
  let F : ℕ → X →L[ℂ] X
    | 0 => ((d⁻¹ : ℝ) : ℂ) • S
    | n + 1 => (r n : ℂ) • (A - Q n)
  have scale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (t : ℝ) (ht : 0 < t) (y : Y) : ‖(t : ℂ) • y‖ = t * ‖y‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hF (i : ℕ) (x : X) : ‖F i x‖ ≤ ‖x‖ := by
    cases i with
    | zero =>
      change ‖((d⁻¹ : ℝ) : ℂ) • S x‖ ≤ ‖x‖
      rw [scale _ (inv_pos.mpr hd)]
      have hs : ‖S‖ ≤ d := by dsimp [d]; linarith
      calc
        _ ≤ d⁻¹ * (d * ‖x‖) := mul_le_mul_of_nonneg_left
          ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
          (inv_nonneg.mpr hd.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    | succ n =>
      change ‖(r n : ℂ) • ((A - Q n) x)‖ ≤ ‖x‖
      rw [scale _ (hr n)]
      calc
        _ ≤ r n * ((r n)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left
          (((A - Q n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))) (hr n).le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (hr n).ne', one_mul]
  obtain ⟨H, nH, iH, cH, sH, J, hJ, hU, hB⟩ :=
    hilbert_core_for_countably_many_contractions U F hF
  letI := nH
  letI := iH
  letI := cH
  letI := sH
  apply factorableLimit_coreTransfer hdim S A J hS hAi hAS hJ ‖V‖ (2 * d)
  · intro x
    rw [hVU]
    exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _))
  · intro x
    have hh := hB 0 x
    change ‖J (((d⁻¹ : ℝ) : ℂ) • S x)‖ ≤ (2 : ℝ) ^ (0 + 1 : ℕ) * ‖J x‖ at hh
    rw [map_smul, scale _ (inv_pos.mpr hd)] at hh
    calc
      ‖J (S x)‖ = d * (d⁻¹ * ‖J (S x)‖) := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      _ ≤ d * ((2 : ℝ) ^ (0 + 1 : ℕ) * ‖J x‖) := mul_le_mul_of_nonneg_left hh hd.le
      _ = _ := by ring
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    refine ⟨m n, c n, fun x => ?_⟩
    rw [← heval n x]
    have hh := hB (n + 1) x
    change ‖J ((r n : ℂ) • ((A - Q n) x))‖ ≤ (2 : ℝ) ^ (n + 2) * ‖J x‖ at hh
    rw [map_smul, scale _ (hr n)] at hh
    change r n * ‖J (A x - Q n x)‖ ≤ _ at hh
    have hone : 1 ≤ ((n : ℝ) + 1) * ε := by
      have hm := mul_lt_mul_of_pos_right hn hε
      rw [inv_mul_cancel₀ hε.ne'] at hm
      nlinarith
    have hcoef : (2 : ℝ) ^ (n + 2) ≤ r n * ε := calc
      (2 : ℝ) ^ (n + 2) = 1 * 2 ^ (n + 2) := (one_mul _).symm
      _ ≤ (((n : ℝ) + 1) * ε) * 2 ^ (n + 2) :=
        mul_le_mul_of_nonneg_right hone (by positivity)
      _ = r n * ε := by dsimp [r]; ring
    by_contra! h
    apply (mul_lt_mul_of_pos_left h (hr n)).not_ge
    calc
      r n * ‖J (A x - Q n x)‖ ≤ _ := hh
      _ ≤ (r n * ε) * ‖J x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = r n * (ε * ‖J x‖) := mul_assoc .. 
```
