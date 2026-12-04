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
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by fun_prop
  exact isClosed_eq hc continuous_const

theorem cmp_rational_ext {m : ℕ} {S : Set (Fin m → ℝ)} (hS : IsClosed S)
    (hq : ∀ q : Fin m → ℚ, (fun i => (q i : ℝ)) ∈ S) : ∀ x, x ∈ S := by
  have hd : DenseRange (Pi.map (fun _ : Fin m => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  intro x
  exact (closure_minimal (by rintro _ ⟨q, rfl⟩; exact hq q) hS) (hd x)

private theorem cmp_factor_min_eq {d : ℕ} (a b : Fin (d + 1) → ℝ)
    (ha : ∀ j, a 0 ≤ a j) (hb : ∀ j, b 0 ≤ b j)
    (he : ∀ t : ℝ, ∏ j, (t - a j) = ∏ j, (t - b j)) : a 0 = b 0 := by
  classical
  have one (u v : Fin (d + 1) → ℝ) (hu : ∀ j, u 0 ≤ u j)
      (h : ∀ t : ℝ, ∏ j, (t - u j) = ∏ j, (t - v j)) : u 0 ≤ v 0 := by
    have hz : ∏ j, (v 0 - u j) = 0 := by
      rw [h]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (sub_self _)
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (hu j).trans (sub_eq_zero.mp hj).symm.le
  exact le_antisymm (one a b ha he) (one b a hb (fun t => (he t).symm))

theorem cmp_continuous_least_root {X : Type*} [TopologicalSpace X] {d : ℕ}
    (Q : X → ℝ → ℝ) (B μ : X → ℝ) (hB : Continuous B) (hpos : ∀ p, 0 < B p)
    (hQ : ∀ t, Continuous fun p => Q p t)
    (hr : ∀ p, ∃ r : Fin (d + 1) → ℝ, r 0 = μ p ∧ (∀ j, r 0 ≤ r j) ∧
      (∀ j, |r j| ≤ B p) ∧ ∀ t, Q p t = ∏ j, (t - r j)) :
    Continuous μ := by
  classical
  rw [continuous_iff_isClosed]
  intro C hC
  let U := Fin (d + 1) → ℝ
  let box : Set U := {u | ∀ j, u j ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  let v (z : X × U) (j : Fin (d + 1)) := B z.1 * z.2 j
  have hv (j : Fin (d + 1)) : Continuous (fun z : X × U => v z j) :=
    (hB.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  let T : Set (X × U) := {z | v z 0 ∈ C} ∩
    ({z | ∀ j, v z 0 ≤ v z j} ∩ {z | ∀ t, Q z.1 t = ∏ j, (t - v z j)})
  have hT : IsClosed T := by
    apply IsClosed.inter
    · exact hC.preimage (hv 0)
    · apply IsClosed.inter
      · exact cmp_all fun j => isClosed_le (hv 0) (hv j)
      · apply cmp_all
        intro t
        apply isClosed_eq ((hQ t).comp continuous_fst)
        change Continuous (fun z : X × U => ∏ j, (t - v z j))
        fun_prop
  have hpj : IsClosed {p | ∃ u ∈ box, (p, u) ∈ T} := by
    simpa only [forall_const] using cmp_closed_locus hbox (fun _ : Unit => T) (fun _ => hT)
  convert hpj using 1
  ext p
  obtain ⟨r, hrμ, hmin, hbound, hfactor⟩ := hr p
  constructor
  · intro hp
    let u : U := fun j => r j / B p
    have hu (j : Fin (d + 1)) : v (p, u) j = r j := by
      change B p * (r j / B p) = r j
      field_simp [(hpos p).ne']
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro j
      apply abs_le.mp
      change |r j / B p| ≤ 1
      rw [abs_div, abs_of_pos (hpos p)]
      exact (div_le_iff₀ (hpos p)).mpr (by simpa using hbound j)
    · change v (p, u) 0 ∈ C
      rw [hu, hrμ]
      exact hp
    · intro j
      simpa only [hu] using hmin j
    · intro t
      simpa only [hu] using hfactor t
  · rintro ⟨u, _, huC, humin, hufactor⟩
    have he := cmp_factor_min_eq r (v (p, u)) hmin humin
      (fun t => (hfactor t).symm.trans (hufactor t))
    change μ p ∈ C
    rw [← hrμ, he]
    exact huC

noncomputable def cmpShift {m n : ℕ} (r : ℝ) (x : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ i, x i • A i) - r • 1

private theorem cmp_cont_shift {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {r : X → ℝ} {x : X → Fin m → ℝ} {A : X → Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hr : Continuous r) (hx : Continuous x) (hA : Continuous A) :
    Continuous (fun z => cmpShift (r z) (x z) (A z)) := by
  unfold cmpShift
  fun_prop

theorem cmp_fixed_locus {X : Type*} [TopologicalSpace X] {m : ℕ} (n : ℕ)
    (μ : X → (Fin m → ℝ) → ℝ) (hc : ∀ x, Continuous (fun p => μ p x)) :
    IsClosed {p | ∃ A ∈ cmpTuples m n, ∀ x, cmpEdge (cmpShift (μ p x) x A)} := by
  let T (x : Fin m → ℝ) : Set (X × (Fin m → Matrix (Fin n) (Fin n) ℝ)) :=
    {z | cmpEdge (cmpShift (μ z.1 x) x z.2)}
  apply cmp_closed_locus (cmp_compact m n) T
  intro x
  have hM : Continuous (fun z : X × (Fin m → Matrix (Fin n) (Fin n) ℝ) =>
      cmpShift (μ z.1 x) x z.2) :=
    cmp_cont_shift ((hc x).comp continuous_fst) continuous_const continuous_snd
  exact IsClosed.preimage hM (cmp_edge_closed n)

theorem cmp_bounded_locus {X : Type*} [TopologicalSpace X] {m : ℕ} (N : ℕ)
    (μ : X → (Fin m → ℝ) → ℝ) (hc : ∀ x, Continuous (fun p => μ p x)) :
    IsClosed (⋃ k : Fin N, {p | ∃ A ∈ cmpTuples m (k.val + 1),
      ∀ x, cmpEdge (cmpShift (μ p x) x A)}) :=
  isClosed_iUnion_of_finite (fun k => cmp_fixed_locus (k.val + 1) μ hc)

theorem cmp_finite_directions {m n : ℕ} (μ : (Fin m → ℝ) → ℝ) (hc : Continuous μ)
    (h : ¬ ∃ A ∈ cmpTuples m n, ∀ x, cmpEdge (cmpShift (μ x) x A)) :
    ∃ F : Finset (Fin m → ℚ), ¬ ∃ A ∈ cmpTuples m n, ∀ q ∈ F,
      cmpEdge (cmpShift (μ (fun i => (q i : ℝ))) (fun i => (q i : ℝ)) A) := by
  let castQ (q : Fin m → ℚ) : Fin m → ℝ := fun i => (q i : ℝ)
  let T (q : Fin m → ℚ) : Set (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
    {A | cmpEdge (cmpShift (μ (castQ q)) (castQ q) A)}
  apply cmp_finite_obstruction (cmp_compact m n) T
  · intro q
    have hM : Continuous (fun A : Fin m → Matrix (Fin n) (Fin n) ℝ =>
        cmpShift (μ (castQ q)) (castQ q) A) :=
      cmp_cont_shift continuous_const continuous_const continuous_id
    exact IsClosed.preimage hM (cmp_edge_closed n)
  · rintro ⟨A, hA, hq⟩
    apply h
    refine ⟨A, hA, ?_⟩
    have hM : Continuous (fun x : Fin m → ℝ => cmpShift (μ x) x A) :=
      cmp_cont_shift hc continuous_id continuous_const
    exact cmp_rational_ext (IsClosed.preimage hM (cmp_edge_closed n)) hq

theorem cmp_bounded_obstruction {m : ℕ} (N : ℕ) (μ : (Fin m → ℝ) → ℝ)
    (hc : Continuous μ)
    (h : ∀ k : Fin N, ¬ ∃ A ∈ cmpTuples m (k.val + 1), ∀ x, cmpEdge (cmpShift (μ x) x A)) :
    ∃ F : Finset (Fin m → ℚ), ∀ k : Fin N, ¬ ∃ A ∈ cmpTuples m (k.val + 1),
      ∀ q ∈ F, cmpEdge (cmpShift (μ (fun i => (q i : ℝ))) (fun i => (q i : ℝ)) A) := by
  classical
  choose F hF using fun k => cmp_finite_directions μ hc (h k)
  refine ⟨Finset.univ.biUnion F, ?_⟩
  intro k
  rintro ⟨A, hA, hf⟩
  exact hF k ⟨A, hA, fun q hq => hf q (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hq⟩)⟩
```
