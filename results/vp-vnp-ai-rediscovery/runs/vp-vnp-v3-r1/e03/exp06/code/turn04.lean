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

def WalkBuild (c : ℕ) (S : Set Poly) (p : Poly) : Prop :=
  ∀ {n T}, WalkStock n T → S ⊆ T → WalkStock (n+c) (insert p T)

theorem walkBuild_gate {S : Set Poly} {p : Poly} (h : WalkGate S p) : WalkBuild 1 S p :=
  fun _ _ ht hs => ht.push (walkGate_mono hs h)

theorem walkBuild_mem {S : Set Poly} {p : Poly} (hp : p ∈ S) : WalkBuild 0 S p := by
  intro n T ht hs
  exact ht.thin (Set.insert_subset (hs hp) (Set.Subset.rfl))

theorem walkBuild_bin {a b : ℕ} {S : Set Poly} {p q z : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) (hz : WalkGate {p,q} z) :
    WalkBuild (a+b+1) S z := by
  intro n T ht hs
  have u := hp ht hs
  have v := hq u (hs.trans (Set.subset_insert p T))
  have hz' : ({p,q} : Set Poly) ⊆ insert q (insert p T) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    tauto
  have last := v.push (walkGate_mono hz' hz)
  have out := last.thin (Set.insert_subset_insert z
    ((Set.subset_insert p T).trans (Set.subset_insert q (insert p T))))
  simpa only [Nat.add_assoc] using out

end Stock



end Problem
