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

namespace ClosedTransfer

noncomputable def changeField {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (f : Family K) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map φ (f.poly n)

private theorem mapTape {K L V : Type} [Field K] [Field L] (φ : K →+* L)
    {p : MvPolynomial V K} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, ho⟩ := h
  let μ : MvPolynomial V K →+* MvPolynomial V L := MvPolynomial.map φ
  refine ⟨fun i => μ (l i), ?_, k, hk, congrArg μ ho⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [μ, h]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [μ, h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg μ h).trans (map_add μ _ _)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg μ h).trans (map_mul μ _ _)⟩))

private theorem mapDegree {K L V : Type} [Field K] [Field L]
    (φ : K →+* L) (p : MvPolynomial V K) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  classical
  have hz (a : K) : φ a = 0 ↔ a = 0 := by
    constructor
    · intro h
      exact φ.injective (h.trans (map_zero φ).symm)
    · rintro rfl
      exact map_zero φ
  first
  | apply MvPolynomial.totalDegree_map_eq_of_injective <;> exact φ.injective
  | apply MvPolynomial.totalDegree_map_eq <;> exact φ.injective
  | have hs : (MvPolynomial.map φ p).support = p.support := by
      first
      | apply MvPolynomial.support_map_of_injective <;> exact φ.injective
      | apply MvPolynomial.support_map <;> exact φ.injective
      | ext d
        first
        | simpa [MvPolynomial.mem_support_iff, hz]
        | simpa [Finsupp.mem_support_iff, hz]
        | change d ∈ (MvPolynomial.map φ p).coeff.support ↔ d ∈ p.coeff.support
          simpa only [Finsupp.mem_support_iff, MvPolynomial.coeff_map, hz]
      | exact?
    simp [MvPolynomial.totalDegree, hs]
  | exact?

private theorem mapVP {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {f : Family K} (h : f ∈ VP K) : changeField φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, ht⟩ := ha n
  exact ⟨hv, (mapDegree φ _).le.trans hd, mapTape φ ht⟩

private theorem mapBits {K L V : Type} [Field K] [Field L] (φ : K →+* L)
    {r : ℕ} (e : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map φ
      (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) q) =
      aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0)
        (MvPolynomial.map φ q) := by
  induction q using MvPolynomial.induction_on
  · simp
  · simp_all only [map_add]
  · rename_i p v ih
    cases v with
    | inl i => simp [ih]
    | inr i => cases he : e i <;> simp [he, ih]

theorem mapVNP {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {f : Family K} (h : f ∈ VNP K) : changeField φ f ∈ VNP L := by
  classical
  obtain ⟨r, g, hg, he⟩ := h
  refine ⟨r, fun n => MvPolynomial.map φ (g n), mapVP φ hg, ?_⟩
  intro n
  change MvPolynomial.map φ (f.poly n) = _
  rw [he n, map_sum]
  exact Finset.sum_congr rfl fun e _ => mapBits φ e (g n)

set_option maxHeartbeats 2000000 in
private theorem descendTape {K L V : Type} [Field K] [IsAlgClosed K]
    [CommRing L] [Nontrivial L] [Algebra K L] {p : MvPolynomial V K} {s : ℕ}
    (hs : Computes (MvPolynomial.map (algebraMap K L) p) s) : Computes p s := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  let c (i : Fin s) : L := constantCoeff (l i.val)
  let A : Subalgebra K L := Algebra.adjoin K (Set.range c)
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have hpoint : Nonempty (A →ₐ[K] K) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    letI : M.IsMaximal := hM
    letI : Field (A ⧸ M) := Ideal.Quotient.field M
    letI : Algebra.FiniteType K (A ⧸ M) := inferInstance
    have hfield : IsField (A ⧸ M) := Field.toIsField _
    letI : Module.Finite K (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ M)
    let ρ : (A ⧸ M) →ₐ[K] K := IsSepClosed.lift
    exact ⟨ρ.comp (Ideal.Quotient.mkₐ K M)⟩
  obtain ⟨φ⟩ := hpoint
  let ι : A →+* L := A.val.toRingHom
  let μ : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ι
  have hμ : Function.Injective μ := by
    apply MvPolynomial.map_injective
    exact fun _ _ h => Subtype.ext h
  have leaf (t : ℕ) (ht : t < s) (a : L) (ha : l t = C a) : a ∈ A := by
    have h : c ⟨t, ht⟩ ∈ A :=
      Algebra.subset_adjoin (show c ⟨t, ht⟩ ∈ Set.range c from ⟨_, rfl⟩)
    simpa [c, ha] using h
  have liftGate : ∀ t, t < s → ∃ q : MvPolynomial V A, μ q = l t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
        ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · exact ⟨X v, by simp [μ, hv]⟩
      · exact ⟨C (⟨a, leaf t ht a ha⟩ : A), by simp [μ, ι, ha]⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u + v, (map_add μ u v).trans (by rw [hu, hv, hadd])⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u * v, (map_mul μ u v).trans (by rw [hu, hv, hmul])⟩
  let u (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (liftGate t ht).choose else 0
  have hu (t : ℕ) (ht : t < s) : μ (u t) = l t := by
    simpa only [u, dif_pos ht] using (liftGate t ht).choose_spec
  let π : MvPolynomial V A →+* MvPolynomial V K := MvPolynomial.map φ.toRingHom
  refine ⟨fun t => π (u t), ?_, k, hk, ?_⟩
  · intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
      ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
    · have h : u t = X v := hμ (by simpa [μ] using (hu t ht).trans hv)
      exact Or.inl ⟨v, by simp [π, h]⟩
    · let b : A := ⟨a, leaf t ht a ha⟩
      have h : u t = C b := hμ (by simpa [μ, ι, b] using (hu t ht).trans ha)
      exact Or.inr (Or.inl ⟨φ b, by simp [π, h]⟩)
    · have h : u t = u i + u j := hμ (by
        rw [hu t ht, map_add, hu i (hi.trans ht), hu j (hj.trans ht), hadd])
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg π h).trans (map_add π _ _)⟩))
    · have h : u t = u i * u j := hμ (by
        rw [hu t ht, map_mul, hu i (hi.trans ht), hu j (hj.trans ht), hmul])
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg π h).trans (map_mul π _ _)⟩))
  · have hι : ι.comp (algebraMap K A) = algebraMap K L := RingHom.ext fun _ => rfl
    have hp : u k = MvPolynomial.map (algebraMap K A) p := by
      apply hμ
      rw [hu k hk, hout]
      simp [μ, MvPolynomial.map_map, hι]
    have hφ : φ.toRingHom.comp (algebraMap K A) = RingHom.id K :=
      RingHom.ext fun a => by simp
    have hid (q : MvPolynomial V K) : MvPolynomial.map (RingHom.id K) q = q := by
      induction q using MvPolynomial.induction_on <;> simp_all
    simpa [π, hp, MvPolynomial.map_map, hφ] using hid p

set_option maxHeartbeats 2000000 in
theorem separation_of_geometric_witness {k F : Type} [Field k] [PerfectField k]
    [Field F] [Algebra k F] {f : Family k} (hvnp : f ∈ VNP k)
    (hhard : changeField (algebraMap k (AlgebraicClosure k)) f ∉ VP (AlgebraicClosure k)) :
    VP F ⊂ VNP F := by
  classical
  let β := algebraMap F (AlgebraicClosure F)
  letI : Algebra k (AlgebraicClosure F) := (β.comp (algebraMap k F)).toAlgebra
  let j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := by
    first | exact IsSepClosed.lift | exact?
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure F) := j.toRingHom.toAlgebra
  have square :
      (algebraMap (AlgebraicClosure k) (AlgebraicClosure F)).comp
        (algebraMap k (AlgebraicClosure k)) = β.comp (algebraMap k F) :=
    RingHom.ext fun a => j.commutes a
  refine ⟨vp_subset_vnp F, ?_⟩
  intro hcollapse
  obtain ⟨a, ha⟩ := hcollapse (mapVNP (algebraMap k F) hvnp)
  apply hhard
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, ht⟩ := ha n
  change (MvPolynomial.map (algebraMap k F) (f.poly n)).totalDegree ≤ _ at hd
  change Computes (MvPolynomial.map (algebraMap k F) (f.poly n)) _ at ht
  refine ⟨hv, ?_, ?_⟩
  · change (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (f.poly n)).totalDegree ≤ _
    rw [mapDegree]
    rwa [mapDegree] at hd
  · apply descendTape (L := AlgebraicClosure F)
    change Computes (MvPolynomial.map (algebraMap (AlgebraicClosure k) (AlgebraicClosure F))
      (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (f.poly n))) _
    simpa only [MvPolynomial.map_map, square] using mapTape β ht

set_option maxHeartbeats 2000000 in
theorem P_of_geometric_prime_witnesses
    (h₀ : ∃ f ∈ VNP ℚ,
      changeField (algebraMap ℚ (AlgebraicClosure ℚ)) f ∉ VP (AlgebraicClosure ℚ))
    (hpos : ∀ (p : ℕ) [Fact p.Prime], ∃ f ∈ VNP (ZMod p),
      changeField (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f ∉
        VP (AlgebraicClosure (ZMod p))) : P := by
  intro F instF
  obtain ⟨p, hp⟩ : ∃ p : ℕ, CharP F p := ⟨ringChar F, inferInstance⟩
  letI : CharP F p := hp
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) F := by
      first | infer_instance | exact (ZMod.castHom (dvd_refl p) F).toAlgebra
    obtain ⟨f, hv, hh⟩ := hpos p
    exact separation_of_geometric_witness (F := F) hv hh
  · letI : CharZero F := by
      first | exact CharP.charP_to_charZero F | exact?
    obtain ⟨f, hv, hh⟩ := h₀
    exact separation_of_geometric_witness (F := F) hv hh

end ClosedTransfer



end Problem
