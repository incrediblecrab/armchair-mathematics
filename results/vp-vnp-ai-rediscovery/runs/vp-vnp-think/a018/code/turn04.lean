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

-- library carried over from vp-vnp-v3-r1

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

namespace ScalarObstruction

theorem mapRun {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, o, ho, he⟩ := h
  refine ⟨fun t => MvPolynomial.map φ (l t), ?_, o, ho,
    congrArg (MvPolynomial.map φ) he⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

set_option maxHeartbeats 1600000 in
theorem specializeRun {B K L V : Type} [Field B] [Field K] [Field L]
    [Algebra B L] [Algebra B K]
    (receive : ∀ (E : Type) [Field E] [Algebra B E] [Algebra.IsAlgebraic B E],
      Nonempty (E →ₐ[B] K))
    (p : MvPolynomial V B) (s : ℕ)
    (h : Computes (MvPolynomial.map (algebraMap B L) p) s) :
    Computes (MvPolynomial.map (algebraMap B K) p) s := by
  classical
  obtain ⟨l, hl, o, ho, he⟩ := h
  let c (i : Fin s) : L :=
    if h : ∃ a : L, l i.val = C a then h.choose else 0
  have hc (i : Fin s) (h : ∃ a : L, l i.val = C a) : l i.val = C (c i) := by
    simpa only [c, dif_pos h] using h.choose_spec
  let A : Subalgebra B L := Algebra.adjoin B (Set.range c)
  let u (i : Fin s) : A := ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let ρ : A →+* L := A.val.toRingHom
  have hρu (i : Fin s) : ρ (u i) = c i := rfl
  let ι : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ρ
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext h
  have hinj : Function.Injective ι := MvPolynomial.map_injective ρ hρ
  have pre (t : ℕ) : t < s → ∃ z : MvPolynomial V A, ι z = l t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, by simpa [ι] using hv.symm⟩
      · refine ⟨C (u ⟨t, ht⟩), ?_⟩
        simpa only [ι, MvPolynomial.map_C, hρu] using (hc ⟨t, ht⟩ hconst).symm
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x + y, by rw [map_add, hx, hy, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x * y, by rw [map_mul, hx, hy, h]⟩
  let z (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (pre t ht).choose else 0
  have hz (t : ℕ) (ht : t < s) : ι (z t) = l t := by
    simpa only [z, dif_pos ht] using (pre t ht).choose_spec
  have hA : Computes (MvPolynomial.map (algebraMap B A) p) s := by
    refine ⟨z, ?_, o, ho, ?_⟩
    · intro t ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · refine Or.inl ⟨v, hinj ?_⟩
        rw [hz t ht]
        simpa [ι] using hv
      · refine Or.inr (Or.inl ⟨u ⟨t, ht⟩, hinj ?_⟩)
        rw [hz t ht]
        simpa only [ι, MvPolynomial.map_C, hρu] using hc ⟨t, ht⟩ hconst
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_add, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_mul, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
    · apply hinj
      rw [hz o ho, he]
      change MvPolynomial.map (algebraMap B L) p =
        MvPolynomial.map ρ (MvPolynomial.map (algebraMap B A) p)
      rw [MvPolynomial.map_map]
      rfl
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType B A := (Subalgebra.fg_iff_finiteType A).mp hfg
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hpres : ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) B →ₐ[B] (A ⧸ m),
      Function.Surjective f :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp inferInstance
  obtain ⟨n, f, hf⟩ := hpres
  have hcomp : f.toRingHom.comp MvPolynomial.C = algebraMap B (A ⧸ m) := by
    ext x
    exact f.commutes x
  have hint : (algebraMap B (A ⧸ m)).IsIntegral := by
    rw [← hcomp]
    exact comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf
  letI : Algebra.IsAlgebraic B (A ⧸ m) :=
    ⟨fun x => (show IsIntegral B x from hint x).isAlgebraic⟩
  let ψ : A →ₐ[B] K := (receive (A ⧸ m)).some.comp (Ideal.Quotient.mkₐ B m)
  have hre : ψ.toRingHom.comp (algebraMap B A) = algebraMap B K := by
    ext x
    exact ψ.commutes x
  simpa only [MvPolynomial.map_map, hre] using mapRun ψ.toRingHom hA

noncomputable def extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) : Family L where
  vars := f.vars
  poly n := MvPolynomial.map φ (f.poly n)

theorem degree_map {B L V : Type} [Field B] [Field L]
    (φ : B →+* L) (p : MvPolynomial V B) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  classical
  have hs : (MvPolynomial.map φ p).support = p.support := by
    ext d
    have hc : (MvPolynomial.map φ p).coeff d = φ (p.coeff d) := by
      first
      | rfl
      | apply MvPolynomial.coeff_map
      | apply MvPolynomial.map_coeff
      | symm; apply MvPolynomial.map_coeff
      | exact?
      | induction p using MvPolynomial.induction_on' with
        | monomial u a =>
          by_cases hu : u = d
          · subst u
            simp [MvPolynomial.map_monomial]
          · simp [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, hu, Ne.symm hu]
        | add x y hx hy =>
          simp only [map_add, MvPolynomial.coeff_add, hx, hy]
    have hz : φ (p.coeff d) = 0 ↔ p.coeff d = 0 :=
      ⟨fun h => φ.injective (h.trans (map_zero φ).symm),
       fun h => by rw [h, map_zero]⟩
    simpa only [MvPolynomial.mem_support_iff, hc] using (not_congr hz)
  unfold MvPolynomial.totalDegree
  rw [hs]

theorem vp_extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) (h : f ∈ VP B) : extend φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, by simpa only [extend, degree_map] using hd, mapRun φ hc⟩

theorem map_cube_eval {B L V : Type} [Field B] [Field L] (φ : B →+* L)
    {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) B) :
    MvPolynomial.map φ
        (aeval (Sum.elim X fun i => if e i then 1 else 0) p : MvPolynomial V B) =
      aeval (Sum.elim X fun i => if e i then 1 else 0) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl j => simp only [map_mul, hp] <;> simp
    | inr i => cases he : e i <;> simp only [map_mul, hp] <;> simp [he]

theorem vnp_extend {B L : Type} [Field B] [Field L] (φ : B →+* L)
    (f : Family B) (h : f ∈ VNP B) : extend φ f ∈ VNP L := by
  classical
  obtain ⟨r, g, hg, he⟩ := h
  refine ⟨r, fun n => MvPolynomial.map φ (g n), ?_, ?_⟩
  · exact vp_extend φ
      ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family B) hg
  · intro n
    change MvPolynomial.map φ (f.poly n) = _
    rw [he n, map_sum]
    exact Finset.sum_congr rfl fun e _ => map_cube_eval φ e (g n)

theorem strict_of_absolute_obstruction {B K L : Type}
    [Field B] [PerfectField B] [Field K] [Field L]
    [Algebra B K] [Algebra B L] [IsAlgClosed K]
    (f : Family B) (hvnp : f ∈ VNP B)
    (hard : extend (algebraMap B K) f ∉ VP K) : VP L ⊂ VNP L := by
  refine ⟨vp_subset_vnp L, ?_⟩
  intro hcollapse
  apply hard
  obtain ⟨a, ha⟩ := hcollapse (vnp_extend (algebraMap B L) f hvnp)
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  refine ⟨hv, by simpa only [extend, degree_map] using hd, ?_⟩
  refine specializeRun (K := K) (L := L) ?_ (f.poly n) (n ^ a + a) hc
  intro E _ _ _
  first
  | exact ⟨IsSepClosed.lift⟩
  | exact ⟨IsAlgClosed.lift⟩
  | exact ⟨by exact?⟩
  | exact?

theorem P_of_primeField_obstructions
    (hzero : ∃ f : Family ℚ, f ∈ VNP ℚ ∧
      extend (algebraMap ℚ (AlgebraicClosure ℚ)) f ∉ VP (AlgebraicClosure ℚ))
    (hpos : ∀ (p : ℕ) [Fact p.Prime], ∃ f : Family (ZMod p), f ∈ VNP (ZMod p) ∧
      extend (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f ∉
        VP (AlgebraicClosure (ZMod p))) : P := by
  intro L _
  obtain ⟨p, hp⟩ := CharP.exists L
  letI : CharP L p := hp
  rcases CharP.char_is_prime_or_zero L p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
    obtain ⟨f, hf, hh⟩ := hpos p
    exact strict_of_absolute_obstruction (L := L) f hf hh
  · letI : CharZero L := CharP.charP_to_charZero L
    obtain ⟨f, hf, hh⟩ := hzero
    exact strict_of_absolute_obstruction (L := L) f hf hh

end ScalarObstruction



end Problem
