```lean
open Set Matrix
open scoped BigOperators

private theorem cmp_all {X I : Type*} [TopologicalSpace X] {H : I → X → Prop}
    (h : ∀ i, IsClosed {x | H i x}) : IsClosed {x | ∀ i, H i x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

private theorem cmp_psd_closed (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | ∀ i j, M j i = M i j} ∩
        {M | ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * ∑ j, M i j * x j} := by
    ext M
    rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨fun i j => by simpa using h.apply i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
    · rintro ⟨h, hx⟩
      exact ⟨by ext i j; simpa using h i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
  rw [heq]
  apply IsClosed.inter
  · exact cmp_all fun i => cmp_all fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact cmp_all fun x => isClosed_le continuous_const (by fun_prop)

def cmpTuples (m n : ℕ) : Set (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i, (A i).PosSemidef) ∧ ∑ i, A i = 1}

private theorem cmp_tuple_bound {m n} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ cmpTuples m n) (i : Fin m) (j k : Fin n) :
    A i j k ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hp, hs⟩ := hA
  have hd (l : Fin n) : A i l l ≤ 1 := by
    have H := congrFun (congrFun hs l) l
    simp [Matrix.sum_apply] at H
    exact H ▸ Finset.single_le_sum (f := fun a => A a l l)
      (fun a _ => (hp a).diag_nonneg) (Finset.mem_univ i)
  let f : Fin 2 → Fin n := ![j, k]
  have H := ((hp i).submatrix f).det_nonneg
  have Hs : A i k j = A i j k := by simpa using (hp i).isHermitian.apply j k
  simp [Matrix.det_fin_two, Matrix.submatrix, f, Hs] at H
  have H' := mul_le_mul (hd j) (hd k) ((hp i).diag_nonneg (i := k)) (by norm_num : (0 : ℝ) ≤ 1)
  constructor <;> nlinarith [sq_nonneg (A i j k + 1), sq_nonneg (A i j k - 1)]

theorem cmp_compact (m n : ℕ) : IsCompact (cmpTuples m n) := by
  have box : IsCompact {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
      ∀ i j k, A i j k ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset _ (fun _ h i j k => cmp_tuple_bound h i j k)
  change IsClosed ({A : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ i, (A i).PosSemidef} ∩
    {A | ∑ i, A i = 1})
  apply IsClosed.inter
  · apply cmp_all
    intro i
    change IsClosed ((fun A : Fin m → Matrix (Fin n) (Fin n) ℝ => A i) ⁻¹'
      {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef})
    exact IsClosed.preimage (continuous_apply i) (cmp_psd_closed n)
  · have hs : Continuous (fun A : Fin m → Matrix (Fin n) (Fin n) ℝ => ∑ i, A i) := by fun_prop
    exact isClosed_eq hs continuous_const

theorem cmp_closed_locus {X A I : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {S : Set A} (hS : IsCompact S) (T : I → Set (X × A)) (hT : ∀ i, IsClosed (T i)) :
    IsClosed {x | ∃ a ∈ S, ∀ i, (x, a) ∈ T i} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : IsClosed {z : X × S | ∀ i, (z.1, (z.2 : A)) ∈ T i} :=
    cmp_all fun i => (hT i).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert hi using 1
  ext x
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨(x, ⟨a, ha⟩), h, rfl⟩
  · rintro ⟨⟨y, a⟩, h, rfl⟩
    exact ⟨a.val, a.property, h⟩

theorem cmp_finite_obstruction {A I : Type*} [TopologicalSpace A]
    {S : Set A} (hS : IsCompact S) (T : I → Set A) (hT : ∀ i, IsClosed (T i))
    (h : ¬ ∃ a ∈ S, ∀ i, a ∈ T i) :
    ∃ F : Finset I, ¬ ∃ a ∈ S, ∀ i ∈ F, a ∈ T i := by
  have hd : Disjoint S (⋂ i, T i) :=
    Set.disjoint_left.mpr fun ⦃a⦄ ha ht => h ⟨a, ha, Set.mem_iInter.mp ht⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subfamily_closed T hT hd
  refine ⟨F, ?_⟩
  rintro ⟨a, ha, ht⟩
  exact Set.disjoint_left.mp hF ha (Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (ht i))

def cmpEdge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.PosSemidef ∧ M.det = 0

theorem cmp_edge_closed (n : ℕ) : IsClosed {M : Matrix (Fin n) (Fin n) ℝ | cmpEdge M} := by
  change IsClosed ({M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} ∩ {M | M.det = 0})
  apply (cmp_psd_closed n).inter
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
    first | fun_prop | simp only [Matrix.det_apply]; fun_prop
  exact isClosed_eq hc continuous_const

theorem cmp_rational_ext {m : ℕ} {S : Set (Fin m → ℝ)} (hS : IsClosed S)
    (hq : ∀ q : Fin m → ℚ, (fun i => (q i : ℝ)) ∈ S) : ∀ x, x ∈ S := by
  have hd : DenseRange (Pi.map (fun _ : Fin m => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  intro x
  exact (closure_minimal (by rintro _ ⟨q, rfl⟩; exact hq q) hS) (hd x)
```
