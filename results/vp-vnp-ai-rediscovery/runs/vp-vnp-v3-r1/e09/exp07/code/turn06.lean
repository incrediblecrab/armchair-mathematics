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

theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

noncomputable def triEnum {ι K : Type} [Fintype ι] [CommSemiring K]
    (accept : Finset ι → Prop) : MvPolynomial ι K := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset ι).powerset,
    if accept s then ∏ e ∈ s, X e else 0

theorem triEnum_layer {ι K : Type} [Fintype ι] [CommSemiring K] (m : ℕ)
    (accept good : Finset ι → Prop) (h : ∀ s, s.card = m ∧ accept s ↔ good s) :
    homogeneousComponent m (triEnum (K := K) accept) = triEnum (K := K) good := by
  classical
  unfold triEnum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ e ∈ s, (X e : MvPolynomial ι K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun e => (X e : MvPolynomial ι K))
      (fun _ => 1) (fun e _ => isHomogeneous_X K e)
  have hc : homogeneousComponent m (∏ e ∈ s, (X e : MvPolynomial ι K)) =
      if m = s.card then ∏ e ∈ s, X e else 0 := homogeneousComponent_of_mem hh
  by_cases hg : good s
  · obtain ⟨hs, ha⟩ := (h s).mpr hg
    rw [if_pos ha, if_pos hg, hc, if_pos hs.symm]
  · by_cases ha : accept s
    · have hn : m ≠ s.card := fun he => hg ((h s).mp ⟨he.symm, ha⟩)
      rw [if_pos ha, if_neg hg, hc, if_neg hn]
    · rw [if_neg ha, if_neg hg, map_zero]

theorem tri_matching_layer {ι K : Type} [Fintype ι] [CommSemiring K] {m : ℕ}
    (p : ι → Fin 3 → Fin m) :
    homogeneousComponent m (triEnum (K := K) (fun s =>
      ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card))) =
    triEnum (K := K) (fun s => ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)) :=
  triEnum_layer _ _ _ (tri_layer_criterion p)

theorem tri_packed_port {W : Type} {k : ℕ}
    (p : Fin k × Fin 3 → W) (hp : Function.Injective p)
    (ports : Fin k → Finset W) (hd : ∀ a, (ports a).card ≤ 2)
    (s : Finset (Fin k)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∃ j : Fin 3, p (a,j) ∉ s.biUnion ports := by
  classical
  by_contra! h
  have hsub : (s ×ˢ (Finset.univ : Finset (Fin 3))).image p ⊆ s.biUnion ports := by
    intro w hw
    obtain ⟨⟨a,j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    exact h a (Finset.mem_product.mp hj).1 j
  have h₁ := Finset.card_le_card hsub
  have h₂ : (s.biUnion ports).card ≤ ∑ _i ∈ s, 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hd i)
  simp [Finset.card_image_of_injective _ hp] at h₁ h₂
  have hpos := Finset.card_pos.mpr hs
  omega

theorem tri_packing_rank {K W : Type} [Field K] [DecidableEq W] {k t : ℕ}
    (p : Fin k × Fin 3 → W) (hp : Function.Injective p)
    (ports : Fin k → Finset W) (hd : ∀ a, (ports a).card ≤ 2)
    (D : Fin k → W → K) (hD : ∀ i w, w ∉ ports i → D i w = 0)
    (B : Fin k → Fin t → K) (A : Fin t → W → K)
    (he : ∀ i a j, (if a = i then 1 else 0) - D i (p (a,j)) =
      ∑ q, B i q * A q (p (a,j))) : k ≤ t := by
  classical
  let L : (Fin t → K) →ₗ[K] (W → K) :=
    { toFun := fun c => ∑ j, c j • A j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro x y; simp [Finset.smul_sum, smul_smul] }
  have hi : LinearIndependent K (L ∘ B) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra h₀
    let s := Finset.univ.filter (fun a => c a ≠ 0)
    have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
    obtain ⟨a, ha, j, hj⟩ := tri_packed_port p hp ports hd s ⟨i, hs⟩
    have hz (l : Fin k) : c l * D l (p (a,j)) = 0 := by
      by_cases hl : c l = 0
      · simp [hl]
      · have hls : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
        have hn : p (a,j) ∉ ports l := fun hw => hj (Finset.mem_biUnion.mpr ⟨l, hls, hw⟩)
        simp [hD l _ hn]
    have hv (l : Fin k) : L (B l) (p (a,j)) = (if a = l then 1 else 0) - D l (p (a,j)) := by
      simpa [L, Finset.sum_apply] using (he l a j).symm
    have hca : c a = 0 := by
      simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hv, mul_sub, hz, mul_ite] using congrFun hc (p (a,j))
    exact (Finset.mem_filter.mp ha).2 hca
  simpa using (LinearIndependent.of_comp L hi).fintype_card_le_finrank



end Problem
