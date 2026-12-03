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

section CoordinateAlgebra

variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

noncomputable def polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    MvPolynomial V F :=
  ∑ m ∈ p.support, monomial m (b.coord i (p.coeff m))

theorem coeff_polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E)
    (m : V →₀ ℕ) : (polyCoord b i p).coeff m = b.coord i (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [polyCoord, coeff_sum, coeff_monomial, hm]
  · have h0 : p.coeff m = 0 := by simpa only [mem_support_iff, not_not] using hm
    simp [polyCoord, coeff_sum, coeff_monomial, hm, h0]

noncomputable def assembleCoords (b : Module.Basis I F E) (u : I → MvPolynomial V F) :
    MvPolynomial V E :=
  ∑ i, C (b i) * map (algebraMap F E) (u i)

theorem assemble_polyCoord (b : Module.Basis I F E) (p : MvPolynomial V E) :
    assembleCoords b (fun i => polyCoord b i p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  simpa [assembleCoords, coeff_sum, coeff_C_mul, coeff_map, coeff_polyCoord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem polyCoord_assemble (b : Module.Basis I F E) (u : I → MvPolynomial V F) (i : I) :
    polyCoord b i (assembleCoords b u) = u i := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_polyCoord]
  simp only [assembleCoords, coeff_sum, coeff_C_mul, coeff_map]
  have h (j : I) : b j * algebraMap F E ((u j).coeff m) = (u j).coeff m • b j := by
    rw [Algebra.smul_def, mul_comm]
  simp [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem polyCoord_add (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p + q) = polyCoord b i p + polyCoord b i q := by
  ext m
  simp [coeff_polyCoord]

theorem polyCoord_sum (b : Module.Basis I F E) (i : I) {J : Type} (t : Finset J)
    (p : J → MvPolynomial V E) :
    polyCoord b i (∑ j ∈ t, p j) = ∑ j ∈ t, polyCoord b i (p j) := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_polyCoord, coeff_sum]

theorem coord_mul_scalar (b : Module.Basis I F E) (i : I) (x y : E) :
    b.coord i (x*y) =
      ∑ j, ∑ k, ((b.coord j x) * (b.coord k y)) * b.coord i (b j * b k) := by
  calc
    _ = b.coord i ((∑ j, b.repr x j • b j) * ∑ k, b.repr y k • b k) := by
      simp only [b.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_assoc]

noncomputable def bitEval {K W : Type} [Field K] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (W ⊕ Fin r) K →ₐ[K] MvPolynomial W K :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem bitEval_map (r : ℕ) (e : Fin r → Bool)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    bitEval e (map (algebraMap F E) p) = map (algebraMap F E) (bitEval e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with v | j
    · simp [bitEval] at hp ⊢
      rw [hp]
    · cases h : e j <;> simp [bitEval, h] at hp ⊢ <;> exact hp

theorem polyCoord_bitEval (b : Module.Basis I F E) (i : I) (r : ℕ)
    (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (bitEval e p) = bitEval e (polyCoord b i p) := by
  have he : bitEval e p = assembleCoords b (fun j => bitEval e (polyCoord b j p)) := by
    conv_lhs => rw [← assemble_polyCoord b p]
    simp only [assembleCoords, map_sum, map_mul, bitEval_map]
    simp [bitEval]
  rw [he, polyCoord_assemble]

theorem polyCoord_bitSum (b : Module.Basis I F E) (i : I) (r : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (∑ e : Fin r → Bool, bitEval e p) =
      ∑ e : Fin r → Bool, bitEval e (polyCoord b i p) := by
  simp only [polyCoord_sum, polyCoord_bitEval]

end CoordinateAlgebra

#check MvPolynomial.totalDegree
#check MvPolynomial.coeff_sum
#check Module.Basis.coord_apply
#check Finsupp.single_apply
#check Finset.sum_comm
#check MvPolynomial.totalDegree_le_of_support_subset
#check MvPolynomial.coeff_X
#check MvPolynomial.coeff_C



end Problem
