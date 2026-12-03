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

open scoped Classical

def walkBit {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else 0

theorem walk_signed_filter {R I K : Type} [CommRing R] [Fintype I] [Fintype K]
    (v : K → I) :
    (∑ e : I → Bool, (∏ i, ((2 : R) * walkBit (e i) - 1)) *
      (∏ k, (walkBit (e (v k)) : R))) =
      if Function.Surjective v then 1 else 0 := by
  classical
  let s (b : Bool) : R := 2 * walkBit b - 1
  change (∑ e : I → Bool, (∏ i, s (e i)) * (∏ k, (walkBit (e (v k)) : R))) = _
  by_cases hv : Function.Surjective v
  · rw [if_pos hv, Finset.sum_eq_single (fun _ => true)]
    · norm_num [s, walkBit]
    · intro e _ he
      by_cases hall : ∀ i, e i = true
      · exact (he (funext hall)).elim
      · obtain ⟨i, hi⟩ : ∃ i, e i ≠ true := by simpa [not_forall] using hall
        obtain ⟨k, hk⟩ := hv i
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        cases hb : e i <;> simp_all [walkBit]
    · simp
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, v k ≠ i := by
      by_contra! h
      exact hv h
    let flip (e : I → Bool) := Function.update e i (!e i)
    have split (e : I → Bool) : (∏ j, s (e j)) =
        s (e i) * ∏ j ∈ Finset.univ.erase i, s (e j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    apply Finset.sum_ninvolution flip
    · intro e
      have hm : (∏ k, (walkBit (flip e (v k)) : R)) =
          ∏ k, (walkBit (e (v k)) : R) := by
        apply Finset.prod_congr rfl
        intro k _
        simp [flip, Function.update_of_ne (hi k)]
      have hw : (∏ j, s (flip e j)) = -(∏ j, s (e j)) := by
        rw [split (flip e), split e]
        have hr : (∏ j ∈ Finset.univ.erase i, s (flip e j)) =
            ∏ j ∈ Finset.univ.erase i, s (e j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hn : s (flip e i) = -s (e i) := by
          cases hb : e i <;> simp [flip, s, walkBit, hb] <;> ring
        rw [hr, hn, neg_mul]
      rw [hw, hm]
      ring
    · intro e _ he
      have h := congrFun he i
      cases hb : e i <;> simp [flip, hb] at h
    · simp
    · intro e
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]

noncomputable def walkDP {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) : ℕ → I → A
  | 0, j => y j
  | t+1, j => y j * ∑ i, walkDP x y t i * x i j

def walkEdges {A I : Type} [CommSemiring A] (x : I → I → A) :
    (t : ℕ) → I → (Fin t → I) → A
  | 0, _, _ => 1
  | t+1, j, u => walkEdges x t (u 0) (fun k => u k.succ) * x (u 0) j

theorem walk_uncons_sum {I A : Type} [Fintype I] [AddCommMonoid A]
    {t : ℕ} (f : (Fin (t+1) → I) → A) :
    ∑ u, f u = ∑ j : I, ∑ u : Fin t → I, f (Fin.cons j u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => I)).sum_comp f, Fintype.sum_prod_type] <;> rfl

theorem walkDP_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) (j : I) :
    walkDP x y t j = ∑ u : Fin t → I, walkEdges x t j u * (y j * ∏ k, y (u k)) := by
  induction t generalizing j with
  | zero => simp [walkDP, walkEdges]
  | succ t ih =>
    rw [walkDP, walk_uncons_sum]
    simp only [walkEdges, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ih]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem walk_total_expand {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) (t : ℕ) :
    (∑ j, walkDP x y t j) = ∑ v : Fin (t+1) → I,
      walkEdges x t (v 0) (fun k => v k.succ) * ∏ k, y (v k) := by
  rw [walk_uncons_sum]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, walkDP_expand]

theorem walk_weighted {A I : Type} [CommRing A] [Fintype I]
    (x : I → I → A) (t : ℕ) :
    (∑ e : I → Bool, (∏ i, ((2 : A) * walkBit (e i) - 1)) *
      ∑ j, walkDP x (fun i => walkBit (e i)) t j) =
    ∑ v : Fin (t+1) → I, if Function.Surjective v then
      walkEdges x t (v 0) (fun k => v k.succ) else 0 := by
  simp_rw [walk_total_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let a := walkEdges x t (v 0) (fun k => v k.succ)
  calc
    _ = ∑ e : I → Bool, ((∏ i, ((2 : A) * walkBit (e i) - 1)) *
          ∏ k, walkBit (e (v k))) * a := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp [a]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, walk_signed_filter]
      split <;> simp [a]

noncomputable def walkVisits {I K : Type} [Fintype K] (v : K → I) : I →₀ ℕ :=
  ∑ k, Finsupp.single (v k) 1

theorem walkVisits_apply {I K : Type} [Fintype K] (v : K → I) (i : I) :
    walkVisits v i = ∑ k, if v k = i then 1 else 0 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih, Finsupp.single_apply]

theorem walkVisits_eq_iff {I : Type} [Fintype I] (v : I → I) :
    walkVisits v = walkVisits (id : I → I) ↔ Function.Surjective v := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hi (k : I) : v k ≠ i := fun hk => hn ⟨k, hk⟩
    have he := congrArg (fun d : I →₀ ℕ => d i) h
    simp [walkVisits_apply, hi] at he
  · intro h
    let e := Equiv.ofBijective v (Finite.surjective_iff_bijective.mp h)
    exact e.sum_comp (fun i : I => Finsupp.single i (1 : ℕ))

theorem walk_mark_monomial {I K A : Type} [Fintype K] [CommSemiring A] (v : K → I) :
    (∏ k, (X (v k) : MvPolynomial I A)) = monomial (walkVisits v) 1 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih]
    change monomial (Finsupp.single (v k) 1) (1 : A) * _ = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem walk_mark_coeff {I A : Type} [Fintype I] [CommSemiring A] (v : I → I) (a : A) :
    (C a * ∏ k, (X (v k) : MvPolynomial I A)).coeff (walkVisits (id : I → I)) =
      if Function.Surjective v then a else 0 := by
  classical
  simp only [walk_mark_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, walkVisits_eq_iff]

theorem walk_sum_perm {I A : Type} [Fintype I] [AddCommMonoid A] (f : (I → I) → A) :
    (∑ v : I → I, if Function.Surjective v then f v else 0) =
      ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij'
    (fun v hv => Equiv.ofBijective v (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hv).2))
    (fun σ _ => (σ : I → I))
    (fun _ _ => Finset.mem_univ _)
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun _ _ => rfl)
    (fun _ _ => Equiv.ext (fun _ => rfl))
    (fun _ _ => rfl)

theorem walk_coeff_eq_perm {I A : Type} [Fintype I] [CommSemiring A] (f : (I → I) → A) :
    (∑ v : I → I, C (f v) * ∏ k, (X (v k) : MvPolynomial I A)).coeff
      (walkVisits (id : I → I)) = ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [walk_mark_coeff]
  exact walk_sum_perm f

noncomputable def walkPath {A : Type} [CommSemiring A] (t : ℕ)
    (x : Fin (t+1) → Fin (t+1) → A) : A :=
  ∑ σ : Equiv.Perm (Fin (t+1)), walkEdges x t (σ 0) (fun k => σ k.succ)

theorem walkEdges_C {A I J : Type} [CommSemiring A] (x : I → I → A)
    (t : ℕ) (j : I) (u : Fin t → I) :
    walkEdges (fun i j => (C (x i j) : MvPolynomial J A)) t j u =
      C (walkEdges x t j u) := by
  induction t generalizing j with
  | zero => simp [walkEdges]
  | succ t ih => simp only [walkEdges, ih, map_mul]

theorem walk_squarefree_path {A : Type} [CommSemiring A] (t : ℕ)
    (x : Fin (t+1) → Fin (t+1) → A) :
    (∑ j, walkDP (fun i k => C (x i k))
      (X : Fin (t+1) → MvPolynomial (Fin (t+1)) A) t j).coeff
        (walkVisits (id : Fin (t+1) → Fin (t+1))) = walkPath t x := by
  rw [walk_total_expand]
  simp only [walkEdges_C]
  exact walk_coeff_eq_perm (fun v => walkEdges x t (v 0) (fun k => v k.succ))

abbrev WalkPoly (R : Type) [CommSemiring R] (m : ℕ) :=
  MvPolynomial ((Fin m × Fin m) ⊕ Fin m) R

noncomputable def walkX {R : Type} [CommSemiring R] {m : ℕ} (i j : Fin m) : WalkPoly R m :=
  X (.inl (i,j))

noncomputable def walkY {R : Type} [CommSemiring R] {m : ℕ} (j : Fin m) : WalkPoly R m :=
  X (.inr j)

noncomputable def walkVerifier (R : Type) [CommRing R] (m t : ℕ) : WalkPoly R m :=
  (∏ i : Fin m, (C (2 : R) * walkY i + C (-1 : R))) *
    ∑ j, walkDP walkX walkY t j

theorem walkVerifier_plug (R : Type) [CommRing R] (m t : ℕ) (e : Fin m → Bool) :
    aeval (Sum.elim (X : Fin m × Fin m → MvPolynomial (Fin m × Fin m) R)
      (fun i => if e i then 1 else 0)) (walkVerifier R m t) =
    (∏ i, ((2 : MvPolynomial (Fin m × Fin m) R) * walkBit (e i) - 1)) *
      ∑ j, walkDP (fun i k => X (i,k)) (fun i => walkBit (e i)) t j := by
  let h : WalkPoly R m →ₐ[R] MvPolynomial (Fin m × Fin m) R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  have hx (i j : Fin m) : h (walkX i j) = X (i,j) := by simp [h, walkX]
  have hy (i : Fin m) : h (walkY i) = walkBit (e i) := by simp [h, walkY, walkBit]
  have hd (l : ℕ) (j : Fin m) : h (walkDP walkX walkY l j) =
      walkDP (fun i k => X (i,k)) (fun i => walkBit (e i)) l j := by
    induction l generalizing j with
    | zero => exact hy j
    | succ l ih => simp only [walkDP, map_mul, map_sum, ih, hx, hy]
  have hc2 : h (C (2 : R)) = 2 := by simp [h]
  have hcm : h (C (-1 : R)) = -1 := by simp [h]
  change h (walkVerifier R m t) = _
  simp only [walkVerifier, map_mul, map_prod, map_add, map_sum, hy, hd, hc2, hcm, sub_eq_add_neg]

theorem walkVerifier_boolean (R : Type) [CommRing R] (n : ℕ) :
    (∑ e : Fin (n+1) → Bool, aeval
      (Sum.elim (X : Fin (n+1) × Fin (n+1) → MvPolynomial (Fin (n+1) × Fin (n+1)) R)
        (fun i => if e i then 1 else 0)) (walkVerifier R (n+1) n)) =
      walkPath n (fun i j => X (i,j)) := by
  simp_rw [walkVerifier_plug]
  rw [walk_weighted]
  exact walk_sum_perm (fun v => walkEdges (fun i j => (X (i,j) :
    MvPolynomial (Fin (n+1) × Fin (n+1)) R)) n (v 0) (fun k => v k.succ))

section Stock
variable {R V : Type} [CommSemiring R]
local notation "Poly" => MvPolynomial V R

def WalkGate (S : Set Poly) (p : Poly) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem walkGate_mono {S T : Set Poly} {p : Poly} (h : S ⊆ T) :
    WalkGate S p → WalkGate T p := by
  rintro (hx | hc | ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩)
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, e⟩))

inductive WalkStock : ℕ → Set Poly → Prop
  | empty : WalkStock 0 ∅
  | push {n S p} : WalkStock n S → WalkGate S p → WalkStock (n+1) (insert p S)
  | thin {n} {S T : Set Poly} : WalkStock n S → T ⊆ S → WalkStock n T

def walkBefore (l : ℕ → Poly) (n : ℕ) : Set Poly := {p | ∃ k < n, l k = p}

theorem walkStock_sound {n : ℕ} {S : Set Poly} (h : WalkStock n S) :
    ∃ l : ℕ → Poly, (∀ k < n, WalkGate (walkBefore l k) (l k)) ∧ S ⊆ walkBefore l n := by
  induction h with
  | empty => exact ⟨fun _ => 0, by simp, Set.empty_subset _⟩
  | thin _ ht ih =>
    obtain ⟨l, hl, hs⟩ := ih
    exact ⟨l, hl, ht.trans hs⟩
  | @push n S p _ hg ih =>
    obtain ⟨l, hl, hs⟩ := ih
    let l' := Function.update l n p
    have old {k : ℕ} (hk : k ≤ n) : walkBefore l k ⊆ walkBefore l' k := by
      rintro q ⟨i, hi, he⟩
      exact ⟨i, hi, by simpa [l', Function.update_of_ne (show i ≠ n by omega)] using he⟩
    refine ⟨l', ?_, ?_⟩
    · intro k hk
      by_cases he : k = n
      · subst k
        simpa [l'] using walkGate_mono (hs.trans (old (le_refl n))) hg
      · have hk' : k < n := by omega
        simpa [l', Function.update_of_ne he] using walkGate_mono (old hk'.le) (hl k hk')
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨n, by omega, by simp [l']⟩
      · obtain ⟨k, hk, he⟩ := old (le_refl n) (hs hq)
        exact ⟨k, by omega, he⟩

theorem walkStock_computes {n s : ℕ} {S : Set Poly} {p : Poly}
    (h : WalkStock n S) (hp : p ∈ S) (hn : n ≤ s) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := walkStock_sound h
  let L : ℕ → Poly := fun k => if k < n then l k else C 0
  obtain ⟨k, hk, he⟩ := hs hp
  refine ⟨L, ?_, k, by omega, by simpa [L, hk] using he⟩
  intro t _
  by_cases ht : t < n
  · rcases hl t ht with hx | hc | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, e⟩ |
        ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, e⟩
    · exact Or.inl (by simpa [L, ht] using hx)
    · exact Or.inr (Or.inl (by simpa [L, ht] using hc))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [L, ht, hi.trans ht, hj.trans ht, ei, ej] using e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [L, ht, hi.trans ht, hj.trans ht, ei, ej] using e⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, ht]⟩)

structure WalkBuild (c : ℕ) (S : Set Poly) (p : Poly) : Prop where
  run : ∀ {n T}, WalkStock n T → S ⊆ T → WalkStock (n+c) (insert p T)

theorem walkBuild_gate {S : Set Poly} {p : Poly} (h : WalkGate S p) : WalkBuild 1 S p := by
  constructor
  intro n T ht hs
  exact ht.push (walkGate_mono hs h)

theorem walkBuild_mem {S : Set Poly} {p : Poly} (hp : p ∈ S) : WalkBuild 0 S p := by
  constructor
  intro n T ht hs
  exact ht.thin (Set.insert_subset (hs hp) (Set.Subset.rfl))

theorem walkBuild_bin {a b : ℕ} {S : Set Poly} {p q z : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) (hz : WalkGate {p,q} z) :
    WalkBuild (a+b+1) S z := by
  constructor
  intro n T ht hs
  have u := hp.run ht hs
  have v := hq.run u (hs.trans (Set.subset_insert p T))
  have hz' : ({p,q} : Set Poly) ⊆ insert q (insert p T) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    tauto
  have last := v.push (walkGate_mono hz' hz)
  have out : WalkStock (n+a+b+1) (insert z T) := last.thin (by
    intro w hw
    simp only [Set.mem_insert_iff] at hw ⊢
    tauto)
  simpa only [Nat.add_assoc] using out

theorem walkBuild_X {S : Set Poly} (v : V) : WalkBuild 1 S (X v) :=
  walkBuild_gate (Or.inl ⟨v,rfl⟩)

theorem walkBuild_C {S : Set Poly} (c : R) : WalkBuild 1 S (C c) :=
  walkBuild_gate (Or.inr (Or.inl ⟨c,rfl⟩))

theorem walkBuild_add {a b : ℕ} {S : Set Poly} {p q : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) : WalkBuild (a+b+1) S (p+q) :=
  walkBuild_bin hp hq (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl⟩)))

theorem walkBuild_mul {a b : ℕ} {S : Set Poly} {p q : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) : WalkBuild (a+b+1) S (p*q) :=
  walkBuild_bin hp hq (Or.inr (Or.inr (Or.inr ⟨p, by simp, q, by simp, rfl⟩)))

theorem walkBuild_sum {I : Type} {S : Set Poly} {c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (s : Finset I) :
    WalkBuild (1+s.card*(c+1)) S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (walkBuild_C (S := S) (0 : R))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rw [show 1 + (s.card*(c+1)+(c+1)) = c+(1+s.card*(c+1))+1 by omega]
    exact walkBuild_add (h i) ih

theorem walkBuild_prod {I : Type} {S : Set Poly} {c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (s : Finset I) :
    WalkBuild (1+s.card*(c+1)) S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (walkBuild_C (S := S) (1 : R))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rw [show 1 + (s.card*(c+1)+(c+1)) = c+(1+s.card*(c+1))+1 by omega]
    exact walkBuild_mul (h i) ih

theorem walkBuild_range {I : Type} [Fintype I] {S : Set Poly} {n c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (hS : WalkStock n S) :
    WalkStock (n+Fintype.card I*c) (Set.range f) := by
  classical
  have allStates (s : Finset I) : ∃ U : Set Poly, WalkStock (n+s.card*c) U ∧
      S ⊆ U ∧ ∀ i ∈ s, f i ∈ U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, by simpa using hS, Set.Subset.rfl, by simp⟩
    | insert i s hi ih =>
      obtain ⟨U, hu, hsu, hf⟩ := ih
      refine ⟨insert (f i) U, ?_, hsu.trans (Set.subset_insert _ _), ?_⟩
      · simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_assoc] using
          (h i).run hu hsu
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hf j hj)
  obtain ⟨U, hu, _, hf⟩ := allStates Finset.univ
  exact hu.thin (by rintro _ ⟨i,rfl⟩; exact hf i (Finset.mem_univ _))

end Stock

theorem walkRow_stock (R : Type) [CommSemiring R] (m t : ℕ) :
    WalkStock (m+t*(m*(3*m+3)))
      (Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)) := by
  induction t with
  | zero =>
    have hb (j : Fin m) : WalkBuild 1 ∅ (walkY (R:=R) j) := walkBuild_X _
    simpa [walkDP] using walkBuild_range hb WalkStock.empty
  | succ t ih =>
    let S := Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)
    have cell (j : Fin m) : WalkBuild (3*m+3) S
        (walkDP (walkX (R:=R)) walkY (t+1) j) := by
      have term (i : Fin m) : WalkBuild 2 S
          (walkDP (walkX (R:=R)) walkY t i * walkX i j) :=
        walkBuild_mul (walkBuild_mem (Set.mem_range_self i)) (walkBuild_X _)
      have hy : WalkBuild 1 S (walkY (R:=R) j) := walkBuild_X _
      have res := walkBuild_mul hy (walkBuild_sum term Finset.univ)
      have ec : 1 + (1 + (Finset.univ : Finset (Fin m)).card * (2+1)) + 1 = 3*m+3 := by
        simp only [Finset.card_univ, Fintype.card_fin]
        ring
      rw [← ec]
      exact res
    simpa [Nat.succ_mul, Nat.add_assoc] using walkBuild_range cell ih

theorem walkVerifier_computes (R : Type) [CommRing R] (m t s : ℕ)
    (hs : m+t*(m*(3*m+3))+(7*m+3) ≤ s) : Computes (walkVerifier R m t) s := by
  let S := Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)
  have val (i : Fin m) : WalkBuild 0 S (walkDP (walkX (R:=R)) walkY t i) :=
    walkBuild_mem (Set.mem_range_self i)
  have wt (i : Fin m) : WalkBuild 5 S (C (2:R) * walkY i + C (-1:R)) :=
    walkBuild_add (walkBuild_mul (walkBuild_C _) (walkBuild_X _)) (walkBuild_C _)
  have hb := walkBuild_mul (walkBuild_prod wt Finset.univ) (walkBuild_sum val Finset.univ)
  have h := hb.run (walkRow_stock R m t) Set.Subset.rfl
  apply walkStock_computes h (Set.mem_insert _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at *
  omega

theorem walk_deg_sum {R V I : Type} [CommSemiring R] (f : I → MvPolynomial V R)
    {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) (s : Finset I) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf i) ih)

theorem walk_deg_prod {R V I : Type} [CommSemiring R] (f : I → MvPolynomial V R)
    {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) (s : Finset I) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hf i) ih)

theorem walkDP_deg (R : Type) [CommSemiring R] [Nontrivial R] (m t : ℕ) (j : Fin m) :
    (walkDP (walkX (R:=R)) walkY t j).totalDegree ≤ 2*t+1 := by
  induction t generalizing j with
  | zero => simp [walkDP, walkY]
  | succ t ih =>
    rw [walkDP]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have ht (i : Fin m) :
        (walkDP (walkX (R:=R)) walkY t i * walkX i j).totalDegree ≤ 2*t+2 := by
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa [walkX, Nat.add_assoc] using Nat.add_le_add_right (ih i) 1
    have hs := walk_deg_sum _ ht Finset.univ
    rw [show (walkY (R:=R) j).totalDegree = 1 from MvPolynomial.totalDegree_X _]
    omega

theorem walkVerifier_deg (R : Type) [CommRing R] [Nontrivial R] (m t : ℕ) :
    (walkVerifier R m t).totalDegree ≤ m+(2*t+1) := by
  unfold walkVerifier
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · have hw (i : Fin m) : (C (2:R)*walkY i + C (-1:R)).totalDegree ≤ 1 := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        simp [walkY]
      · simp
    simpa using walk_deg_prod _ hw Finset.univ
  · exact walk_deg_sum _ (walkDP_deg R m t) Finset.univ

theorem walk_budget (n : ℕ) :
    (n+1)+n*((n+1)*(3*(n+1)+3))+(7*(n+1)+3) ≤ n^64+64 := by
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  calc
    _ ≤ (n+2)^8 := by ring_nf; omega
    _ ≤ (n+2)^64 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := by change (n+2)^64 ≤ (n+2)^64+64; omega

noncomputable def walkVerifierFamily (R : Type) [CommRing R] : Family R where
  vars n := (Fin (n+1) × Fin (n+1)) ⊕ Fin (n+1)
  poly n := walkVerifier R (n+1) n

theorem walkVerifier_vp (R : Type) [CommRing R] [Nontrivial R] : walkVerifierFamily R ∈ VP R := by
  refine ⟨64, fun n => ⟨?_, ?_, walkVerifier_computes R (n+1) n _ (walk_budget n)⟩⟩
  · change Fintype.card ((Fin (n+1) × Fin (n+1)) ⊕ Fin (n+1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    apply le_trans ?_ (walk_budget n)
    ring_nf
    omega
  · apply (walkVerifier_deg R (n+1) n).trans
    apply le_trans ?_ (walk_budget n)
    ring_nf
    omega

noncomputable def compactPathFamily (R : Type) [CommSemiring R] : Family R where
  vars n := Fin (n+1) × Fin (n+1)
  poly n := walkPath n (fun i j => X (i,j))

theorem compactPath_vnp (R : Type) [CommRing R] [Nontrivial R] : compactPathFamily R ∈ VNP R := by
  refine ⟨fun n => n+1, fun n => walkVerifier R (n+1) n, ?_, ?_⟩
  · exact walkVerifier_vp R
  · intro n
    exact (walkVerifier_boolean R n).symm



end Problem
