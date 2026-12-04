```lean
open scoped Kronecker

noncomputable def fibrePull {d m : Type*} [Fintype d] (L : Matrix d m ℝ) :
    Matrix d d ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun A := L.conjTranspose * A * L
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem fibrePull_entry {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i j : m) :
    fibrePull L A i j = ∑ k, ∑ l, L k i * A k l * L l j := by
  change (L.conjTranspose * A * L) i j = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, mul_assoc]

theorem fibrePull_q {d m : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (A : Matrix d d ℝ) (z : m → ℝ) :
    glueQ (fibrePull L A) z = glueQ A (L.mulVec z) := by
  let R : Matrix m Unit ℝ := fun i _ => z i
  have hc : fibrePull R (fibrePull L A) = fibrePull (L * R) A := by
    simp [fibrePull, Matrix.mul_assoc]
  calc
    glueQ (fibrePull L A) z = fibrePull R (fibrePull L A) () () :=
      (fibrePull_entry R (fibrePull L A) () ()).symm
    _ = fibrePull (L * R) A () () := by rw [hc]
    _ = _ := fibrePull_entry (L * R) A () ()

noncomputable def fibreTensorColumns {n b : Type*}
    (y : b → n → ℝ) (U : Matrix b b ℝ) : Matrix (b × n) b ℝ :=
  fun q i => U q.1 i * y i q.2

theorem fibreTensorColumns_entry {n b : Type*} [Fintype n] [Fintype b] [DecidableEq b]
    (y : b → n → ℝ) (U : Matrix b b ℝ) (Y : Matrix n n ℝ) (i j : b) :
    fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y) i j =
      (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l := by
  classical
  let L := fibreTensorColumns y U
  have h (r : b) (k : n) :
      (((1 : Matrix b b ℝ) ⊗ₖ Y) * L) (r,k) j = U r j * ∑ l, Y k l * y j l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [L, fibreTensorColumns, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  change (L.conjTranspose * ((1 : Matrix b b ℝ) ⊗ₖ Y) * L) i j = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  simp only [Matrix.conjTranspose_apply, star_trivial, L, fibreTensorColumns, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fibre_finite_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (F : Set E) :
    ∃ S : Finset E, (S : Set E) ⊆ F ∧ F ⊆ Submodule.span ℝ (S : Set E) := by
  classical
  let U (S : Finset E) := Submodule.span ℝ (S : Set E)
  have aux (k : ℕ) : ∀ S : Finset E, (S : Set E) ⊆ F →
      Module.finrank ℝ E - Module.finrank ℝ (U S) = k →
      ∃ R : Finset E, (R : Set E) ⊆ F ∧ F ⊆ U R := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hk
      by_cases hd : F ⊆ U S
      · exact ⟨S, hS, hd⟩
      obtain ⟨a, ha, hn⟩ : ∃ a ∈ F, a ∉ U S := by
        by_contra! h
        exact hd h
      let R := insert a S
      have hR : (R : Set E) ⊆ F := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ha
        · exact hS hv
      have hs : U S < U R := by
        have hle : U S ≤ U R :=
          Submodule.span_mono (fun _ hv => Finset.mem_insert_of_mem hv)
        apply lt_of_le_of_ne hle
        intro he
        apply hn
        rw [he]
        exact Submodule.subset_span (show a ∈ (R : Set E) from Finset.mem_insert_self a S)
      have hr := Submodule.finrank_lt_finrank_of_lt hs
      have hb : Module.finrank ℝ (U R) ≤ Module.finrank ℝ E := (U R).finrank_le
      exact ih _ (by omega : Module.finrank ℝ E - Module.finrank ℝ (U R) < k) R hR rfl
  exact aux _ ∅ (by simp) rfl

theorem fibre_finset_synthesis {m : Type*} (S : Finset (m → ℝ)) (w : m → ℝ)
    (hw : w ∈ Submodule.span ℝ (S : Set (m → ℝ))) :
    ∃ z : S → ℝ, Matrix.mulVec (fun (k : m) (i : S) => i.val k) z = w := by
  classical
  let L : Matrix m S ℝ := fun k i => i.val k
  have hr : Submodule.span ℝ (S : Set (m → ℝ)) ≤ LinearMap.range L.mulVecLin := by
    apply Submodule.span_le.mpr
    intro a ha
    let i : S := ⟨a, ha⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext k
    change (∑ j : S, L k j * (if j = i then 1 else 0)) = a k
    simp [mul_ite, L, i]
  exact hr hw

def fibreUnion {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Set (m → ℝ) :=
  {w | ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0}

def fibreFamilyEntries {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Prop :=
  ∀ (b : Type) [Fintype b] (L : Matrix m b ℝ) (y : b → n → ℝ),
    (∀ i, ∑ k, y i k^2 = 1) →
    (∀ i, (T (1 - Matrix.vecMulVec (y i) (y i))).mulVec (fun k => L k i) = 0) →
    ∃ U : Matrix b b ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      (∑ k, ∑ l, L k i * T Y k l * L l j) =
        (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l

theorem fibre_glueQ_scaleVec {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (v : m → ℝ) (r : ℝ) : glueQ A (r • v) = r^2 * glueQ A v := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_glueQ_sub {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    (v : m → ℝ) : glueQ (A - B) v = glueQ A v - glueQ B v := by
  simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fibre_psd_contact {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.PosSemidef)
    (hcut : ∀ s : ℝ, 0 < s → ¬ (A - s • (1 : Matrix m m ℝ)).PosSemidef) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  by_contra! h
  let Z := Metric.sphere (0 : m → ℝ) 1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℝ × Z → ℝ := fun q =>
    glueQ A q.2.val - q.1 * glueQ (1 : Matrix m m ℝ) q.2.val
  have hc (M : Matrix m m ℝ) : Continuous (fun q : ℝ × Z => glueQ M q.2.val) := by
    have hk (k : m) : Continuous (fun q : ℝ × Z => q.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have H (S : Finset m) (g : m → ℝ × Z → ℝ) (hg : ∀ j, Continuous (g j)) :
        Continuous (fun q => ∑ j ∈ S, g j q) := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ × Z => (0 : ℝ)))
      | insert i S hi ih =>
        simpa only [Finset.sum_insert hi, Pi.add_def] using (hg i).add ih
    let G (i j : m) (q : ℝ × Z) := q.2.val i * M i j * q.2.val j
    have hG (i j : m) : Continuous (G i j) := by
      simpa only [G, Pi.mul_def] using ((hk i).mul (continuous_const (y := M i j))).mul (hk j)
    exact H Finset.univ (fun i q => ∑ j, G i j q) (fun i => H Finset.univ (G i) (hG i))
  have hF : Continuous F := (hc A).sub (continuous_fst.mul (hc 1))
  have h0 (z : Z) : 0 < F (0,z) := by
    have hz : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere] using z.property
    have hn : z.val ≠ 0 := by intro he; simp [he] at hz
    have hp := hA.dotProduct_mulVec_nonneg z.val
    have hne := mt (hA.dotProduct_mulVec_zero_iff (x := z.val)).mp (h z.val hn)
    simpa [F, glueQ_eq] using lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (faceSchur_pos_near F hF h0)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]; linarith
  have hall : ∀ z : Z, 0 < F (s,z) := hball hsball
  apply hcut s hs
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    change A j i - s * (1 : Matrix m m ℝ) j i = A i j - s * (1 : Matrix m m ℝ) i j
    simp [hij, Matrix.one_apply, eq_comm]
  · intro v
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Z := by
      change u ∈ Metric.sphere (0 : m → ℝ) 1
      simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
    have hh := hall ⟨u, hu⟩
    change 0 < glueQ A (‖v‖⁻¹ • v) - s * glueQ (1 : Matrix m m ℝ) (‖v‖⁻¹ • v) at hh
    rw [fibre_glueQ_scaleVec, fibre_glueQ_scaleVec] at hh
    exact (pos_of_mul_pos_right (show 0 < ‖v‖⁻¹^2 *
      (glueQ A v - s * glueQ (1 : Matrix m m ℝ) v) by linarith only [hh])
      (sq_nonneg _)).le

theorem fibre_q_one {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    glueQ (1 : Matrix n n ℝ) a = ∑ i, a i^2 := by
  simp [glueQ, Matrix.one_apply, mul_ite, ite_mul, pow_two]

theorem fibre_q_outer {n : Type*} [Fintype n] (y a : n → ℝ) :
    glueQ (Matrix.vecMulVec y y) a = (∑ i, a i*y i)^2 := by
  simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_threshold_common_kernel {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (B : Matrix m m ℝ)
    (hiff : ∀ H : Matrix n n ℝ, H.IsSymm → (H.PosSemidef ↔ (T H + B).PosSemidef))
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) :
    ∃ w : m → ℝ, w ≠ 0 ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 ∧
      B.mulVec w = 0 := by
  let D : Matrix n n ℝ := 1 - Matrix.vecMulVec y y
  have symD : D.IsSymm := by
    ext i j
    change (1 : Matrix n n ℝ) j i - y j * y i = (1 : Matrix n n ℝ) i j - y i * y j
    simp [Matrix.one_apply, eq_comm, mul_comm]
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrFun (congrFun symD i) j
    · intro a
      rw [← glueQ_eq]
      change 0 ≤ glueQ (1 - Matrix.vecMulVec y y) a
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a y
      simpa only [hy, mul_one] using sub_nonneg.mpr h
  have hB : B.PosSemidef := by
    simpa using (hiff 0 (by simp [Matrix.IsSymm])).mp Matrix.PosSemidef.zero
  have hneg (s : ℝ) (hs : 0 < s) : ¬ (D - s • (1 : Matrix n n ℝ)).PosSemidef := by
    intro h
    have hp := h.dotProduct_mulVec_nonneg y
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul] at hp
    have hDy : glueQ D y = 0 := by
      change glueQ (1 - Matrix.vecMulVec y y) y = 0
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      simpa only [← pow_two, hy] using (show (1 : ℝ) - 1^2 = 0 by norm_num)
    rw [hDy, fibre_q_one, hy] at hp
    linarith
  have hcut (s : ℝ) (hs : 0 < s) : ¬ (T D + B - s • (1 : Matrix m m ℝ)).PosSemidef := by
    intro h
    apply hneg s hs
    apply (hiff _ ?_).mpr
    · simpa only [map_sub, map_smul, hI, sub_add_eq_add_sub] using h
    · ext i j
      have hh := congrFun (congrFun symD i) j
      change D j i - s * (1 : Matrix n n ℝ) j i = D i j - s * (1 : Matrix n n ℝ) i j
      change D j i = D i j at hh
      simp [hh, Matrix.one_apply, eq_comm]
  obtain ⟨w, hw, hk⟩ := fibre_psd_contact _ ((hT D hD).add hB) hcut
  have hs0 : glueQ (T D + B) w = 0 := by simp [glueQ_eq, hk]
  rw [glueQ_add, glueQ_eq, glueQ_eq] at hs0
  have h1 := (hT D hD).dotProduct_mulVec_nonneg w
  have h2 := hB.dotProduct_mulVec_nonneg w
  exact ⟨w, hw, (hT D hD).dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1]),
    hB.dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1])⟩

private theorem fibre_sqsum_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k, v k^2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i))

theorem fibre_eval_of_family {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hI : T 1 = 1) (hrep : fibreFamilyEntries T)
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) (w : m → ℝ)
    (hk : (T (1 - Matrix.vecMulVec y y)).mulVec w = 0)
    (H : Matrix n n ℝ) (hH : H.IsSymm) :
    glueQ (T H) w = (∑ k, w k^2) * glueQ H y := by
  obtain ⟨U, hU⟩ := hrep Unit (fun k _ => w k) (fun _ => y) (fun _ => hy) (fun _ => hk)
  have he (M : Matrix n n ℝ) (hM : M.IsSymm) :
      glueQ (T M) w = (U () () * U () ()) * glueQ M y := by
    simpa [glueQ] using hU M hM () ()
  have h1 := he 1 (by simp [Matrix.IsSymm])
  rw [hI, fibre_q_one, fibre_q_one, hy, mul_one] at h1
  rw [h1, he H hH]

open scoped Classical in
theorem fibre_compressed_threshold_of_entries {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (hrep : fibreFamilyEntries T) :
    ∃ S : Finset (m → ℝ), ∃ y : S → n → ℝ, ∃ U : Matrix S S ℝ,
      let L : Matrix m S ℝ := fun k i => i.val k
      let J := fibreTensorColumns y U
      (S : Set (m → ℝ)) ⊆ fibreUnion T ∧
      (∀ w ∈ Submodule.span ℝ (fibreUnion T), ∃ z, L.mulVec z = w) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm →
        fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y)) ∧
      (∀ z : S → ℝ, glueQ (1 : Matrix m m ℝ) (L.mulVec z) =
        glueQ (1 : Matrix (S × n) (S × n) ℝ) (J.mulVec z)) ∧
      ∀ (c : Type) [Fintype c] (Q : Matrix n n ℝ) (V : Matrix c m ℝ), Q.IsSymm →
        (∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (T Y - V.conjTranspose * V).PosSemidef)) →
        ∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) -
            (V * L).conjTranspose * (V * L)).PosSemidef) := by
  classical
  obtain ⟨S, hs, hcov⟩ := fibre_finite_span (fibreUnion T)
  let L : Matrix m S ℝ := fun k i => i.val k
  have hlabel (i : S) : ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧
      (T (1 - Matrix.vecMulVec y y)).mulVec i.val = 0 := hs i.property
  choose y hy hk using hlabel
  obtain ⟨U, hU⟩ := hrep S L y hy hk
  let J := fibreTensorColumns y U
  have hspan (w) (hw : w ∈ Submodule.span ℝ (fibreUnion T)) : ∃ z, L.mulVec z = w :=
    fibre_finset_synthesis S w ((Submodule.span_le.mpr hcov) hw)
  have hall (Y : Matrix n n ℝ) (hY : Y.IsSymm) :
      fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) := by
    ext i j
    exact (fibrePull_entry L (T Y) i j).trans
      ((hU Y hY i j).trans (fibreTensorColumns_entry y U Y i j).symm)
  refine ⟨S, y, U, hs, hspan, hall, ?_, ?_⟩
  · have h := hall 1 (by simp [Matrix.IsSymm])
    rw [hI, Matrix.one_kronecker_one] at h
    intro z
    rw [← fibrePull_q, h, fibrePull_q]
  · intro c _ Q V hQ hiff Y hY
    let B := T Q - V.conjTranspose * V
    have hshift (H : Matrix n n ℝ) (hH : H.IsSymm) :
        H.PosSemidef ↔ (T H + B).PosSemidef := by
      simpa only [B, add_sub_cancel_right, map_add, add_sub_assoc] using hiff (H+Q) (hH.add hQ)
    have hg : fibrePull L (V.conjTranspose * V) = (V * L).conjTranspose * (V * L) := by
      simp [fibrePull, Matrix.mul_assoc]
    rw [← hall Y hY, ← hg, ← map_sub]
    constructor
    · intro h
      exact ((hiff Y hY).mp h).conjTranspose_mul_mul_same L
    · intro h
      apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      refine ⟨?_, ?_⟩
      · ext i j
        exact congrFun (congrFun (hY.sub hQ) i) j
      intro v
      rw [← glueQ_eq]
      by_cases hv : v = 0
      · simp [hv, glueQ]
      have hp := fibre_sqsum_pos hv
      let r := (Real.sqrt (∑ k, v k^2))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
      let a := r • v
      have ha : ∑ k, a k^2 = 1 := by
        simp only [a, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        simpa only [r, inv_pow, Real.sq_sqrt hp.le] using inv_mul_cancel₀ hp.ne'
      obtain ⟨w, hw, hk', hb⟩ := fibre_threshold_common_kernel T hT hI B hshift a ha
      have hwF : w ∈ fibreUnion T := ⟨a, ha, hk'⟩
      obtain ⟨z, hz⟩ := hspan w (Submodule.subset_span hwF)
      have ht := h.dotProduct_mulVec_nonneg z
      rw [← glueQ_eq, fibrePull_q, hz] at ht
      have he : T Y - V.conjTranspose * V = T (Y-Q) + B := by
        dsimp only [B]
        rw [map_sub]
        abel
      have hBw : glueQ B w = 0 := by simp [glueQ_eq, hb]
      rw [he, glueQ_add, hBw, add_zero,
        fibre_eval_of_family T hI hrep a ha w hk' (Y-Q) (hY.sub hQ)] at ht
      have haa := nonneg_of_mul_nonneg_right ht (fibre_sqsum_pos hw)
      change 0 ≤ glueQ (Y-Q) (r • v) at haa
      rw [fibre_glueQ_scaleVec] at haa
      exact nonneg_of_mul_nonneg_right haa (sq_pos_of_pos hr)
```
