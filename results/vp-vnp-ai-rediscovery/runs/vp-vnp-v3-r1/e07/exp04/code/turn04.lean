import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

theorem bp_rank_factor {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) :
    ∃ (U : Matrix I (Fin A.rank) K) (W : Matrix (Fin A.rank) J K), A = U * W := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let c (j : J) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let b := Module.finBasis K S
  have h : A.rank = Module.finrank K S := A.rank_eq_finrank_span_cols
  rw [h]
  refine ⟨fun i u => (b u).val i, fun u j => b.repr (c j) u, ?_⟩
  ext i j
  let ev : S →ₗ[K] K := (LinearMap.proj i).comp S.subtype
  have hh := congrArg ev (b.sum_repr (c j))
  change A i j = ∑ u, ev (b u) * (b.repr (c j)) u
  calc
    _ = ev (c j) := rfl
    _ = ∑ u, (b.repr (c j)) u * ev (b u) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hh.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def bpLinear {K V I : Type} [CommSemiring K] [Fintype I]
    (L : I → MvPolynomial V K) (u : I → K) : MvPolynomial V K :=
  ∑ i, C (u i) * L i

noncomputable def bpRead {K V I J : Type} [CommSemiring K] [Fintype I] [Fintype J]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (A : Matrix I J K) : MvPolynomial V K :=
  ∑ i, ∑ j, C (A i j) * (L i * R j)

theorem bp_cycle_sum {I J T M : Type} [Fintype I] [Fintype J] [Fintype T]
    [AddCommMonoid M] (H : I → J → T → M) :
    (∑ i, ∑ j, ∑ k, H i j k) = ∑ k, ∑ i, ∑ j, H i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, H i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem bpRead_mul {K V I J T : Type} [CommSemiring K]
    [Fintype I] [Fintype J] [Fintype T]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (U : Matrix I T K) (W : Matrix T J K) :
    bpRead L R (U * W) =
      ∑ k, bpLinear L (fun i => U i k) * bpLinear R (W k) := by
  classical
  simp only [bpRead, bpLinear, Matrix.mul_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [bp_cycle_sum]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bp_budget_iff {K V D : Type} [Field K] [Fintype D]
    {I J : D → Type} [∀ z, Fintype (I z)] [∀ z, Fintype (J z)]
    (L : ∀ z, I z → MvPolynomial V K) (R : ∀ z, J z → MvPolynomial V K)
    (p : MvPolynomial V K) (t : ℕ) :
    (∃ A : ∀ z, Matrix (I z) (J z) K,
      (∑ z, (A z).rank) ≤ t ∧ p = ∑ z, bpRead (L z) (R z) (A z)) ↔
    ∃ (m : D → ℕ) (u : ∀ z, Fin (m z) → I z → K) (w : ∀ z, Fin (m z) → J z → K),
      (∑ z, m z) ≤ t ∧
        p = ∑ z, ∑ k, bpLinear (L z) (u z k) * bpLinear (R z) (w z k) := by
  classical
  constructor
  · rintro ⟨A, ht, hp⟩
    choose U W h using fun z => bp_rank_factor (A z)
    refine ⟨fun z => (A z).rank, fun z k i => U z i k, W, ht, hp.trans ?_⟩
    exact Finset.sum_congr rfl fun z _ =>
      (congrArg (bpRead (L z) (R z)) (h z)).trans (bpRead_mul _ _ _ _)
  · rintro ⟨m, u, w, ht, hp⟩
    let U (z : D) : Matrix (I z) (Fin (m z)) K := fun i k => u z k i
    let W (z : D) : Matrix (Fin (m z)) (J z) K := w z
    have hr (z : D) : (U z * W z).rank ≤ m z := by
      exact (Matrix.rank_mul_le_left (U z) (W z)).trans (by simpa using (U z).rank_le_card_width)
    exact ⟨fun z => U z * W z, (Finset.sum_le_sum fun z _ => hr z).trans ht,
      hp.trans (Finset.sum_congr rfl fun z _ => (bpRead_mul (L z) (R z) (U z) (W z)).symm)⟩

section
variable {K V : Type} [Field K]
noncomputable def bpCoord (K : Type) [Field K] (s : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span (X '' (s : Set V))

noncomputable def bpKill (K : Type) [Field K] (s : Finset V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K := by
  classical
  exact aeval (fun v => if v ∈ s then 0 else X v)

theorem bpCoord_eq_ker (s : Finset V) :
    bpCoord K s = RingHom.ker (bpKill K s).toRingHom := by
  classical
  let q := Ideal.Quotient.mkₐ K (bpCoord K s)
  have he : q.comp (bpKill K s) = q := by
    ext1 v
    by_cases hv : v ∈ s
    · have hq : q (X v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨v, hv, rfl⟩)
      simp [bpKill, hv, hq]
    · simp [bpKill, hv]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change bpKill K s (X v) = 0
    simpa [bpKill] using hv
  · intro p hp
    change bpKill K s p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]

theorem bpCoord_height [Fintype V] (s : Finset V) :
    (s.card : ℕ∞) ≤ (bpCoord K s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    letI : (bpCoord K s).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    letI : (bpCoord K (insert v s)).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    have hlt : bpCoord K s < bpCoord K (insert v s) := by
      apply lt_of_le_of_ne
      · exact Ideal.span_mono (Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
      · intro he
        have hx : X v ∈ bpCoord K (insert v s) :=
          Ideal.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
        rw [← he, bpCoord_eq_ker] at hx
        change bpKill K s (X v) = 0 at hx
        simpa [bpKill, hv] using hx
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_right ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

#check Ideal.minimalPrimes
#check Ideal.MinimalPrime
#check Ideal.IsPrime.mul_mem_iff_mem_or_mem
#check Ideal.IsPrime.prod_mem_iff
#check Ideal.mul_mem_left
#check Ideal.mul_mem_right
#check Ideal.Quotient.eq_zero_iff_mem
#check Set.ncard_range_le
#check Set.Finite.ncard_le_of_surjective
#check Fintype.card_le_of_injective
#check Finset.card_filter
#check ENat.coe_le_coe
#check MvPolynomial.constantCoeff
#check MvPolynomial.constantCoeff_eq
#check MvPolynomial.coeff_zero_eq_constantCoeff
#check MvPolynomial.pderiv_sum
#check Pi.single_eq_same
#check Pi.single_eq_of_ne
end



end Problem
