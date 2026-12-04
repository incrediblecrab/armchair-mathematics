```lean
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
      have hr : Module.finrank ℝ (U S) < Module.finrank ℝ (U R) :=
        Submodule.finrank_lt_finrank_of_lt hs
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

theorem fibre_spanning_columns {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) :
    ∃ S : Finset (m → ℝ), ∃ y : S → n → ℝ,
      (∀ i, ∑ k, y i k ^ 2 = 1) ∧
      (∀ i, (T (1 - Matrix.vecMulVec (y i) (y i))).mulVec i.val = 0) ∧
      ∀ w ∈ Submodule.span ℝ (fibreUnion T), ∃ z : S → ℝ,
        Matrix.mulVec (fun (k : m) (i : S) => i.val k) z = w := by
  classical
  obtain ⟨S, hs, hcov⟩ := fibre_finite_span (fibreUnion T)
  have hlabel (i : S) : ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧
      (T (1 - Matrix.vecMulVec y y)).mulVec i.val = 0 := hs i.property
  choose y hy hk using hlabel
  refine ⟨S, y, hy, hk, ?_⟩
  intro w hw
  exact fibre_finset_synthesis S w ((Submodule.span_le.mpr hcov) hw)

def fibreFamilyEntries {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Prop :=
  ∀ (b : Type) [Fintype b] (L : Matrix m b ℝ) (y : b → n → ℝ),
    (∀ i, ∑ k, y i k^2 = 1) →
    (∀ i, (T (1 - Matrix.vecMulVec (y i) (y i))).mulVec (fun k => L k i) = 0) →
    ∃ U : Matrix b b ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      (∑ k, ∑ l, L k i * T Y k l * L l j) =
        (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l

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
  rw [hI] at h1
  have q1 {d : Type} [Fintype d] [DecidableEq d] (v : d → ℝ) :
      glueQ (1 : Matrix d d ℝ) v = ∑ k, v k^2 := by
    simp [glueQ, Matrix.one_apply, mul_ite, ite_mul, pow_two]
  rw [q1, q1, hy, mul_one] at h1
  rw [h1, he H hH]
```
