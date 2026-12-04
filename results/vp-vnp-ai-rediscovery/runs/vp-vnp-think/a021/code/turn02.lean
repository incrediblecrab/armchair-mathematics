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

open Function in
theorem fold_witness_orbits_char_two {V : Type} {r q s k : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : Computes p s)
    (σ : Fin r → Fin r) (hperiod : ∀ i, (σ^[2 ^ k]) i = i)
    (hsym : rename (Sum.map (id : V → V) σ) p = p)
    (ρ : Fin r → Fin q) (honto : Function.Surjective ρ)
    (horbit : ∀ i j, ρ i = ρ j ↔ ∃ m : ℕ, (σ^[m]) i = j) :
    let p' := rename (Sum.map (id : V → V) ρ) p
    Computes p' s ∧ p'.totalDegree ≤ p.totalDegree ∧
      (∑ e : Fin r → Bool, plugBits e p) = ∑ b : Fin q → Bool, plugBits b p' := by
  classical
  refine ⟨computes_rename _ hp, MvPolynomial.totalDegree_rename_le _ _, ?_⟩
  have evRename {t : ℕ} (a : Fin r → Fin t) (b : Fin t → Bool)
      (z : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      plugBits b (rename (Sum.map (id : V → V) a) z) = plugBits (b ∘ a) z := by
    unfold plugBits
    induction z using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, hf]
      cases i <;> simp [Sum.map, Function.comp_def]
  have invIter {A B : Type} (u : A → A) (f : A → B) (hf : ∀ x, f (u x) = f x) :
      ∀ (m : ℕ) (x : A), f ((u^[m]) x) = f x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      exact (ih (u x)).trans (hf x)
  let E := Fin r → Bool
  let τ : E → E := fun e => e ∘ σ
  let w : E → MvPolynomial V (ZMod 2) := fun e => plugBits e p
  have hw (e : E) : w (τ e) = w e := by
    change plugBits (e ∘ σ) p = plugBits e p
    rw [← evRename σ e p, hsym]
  have hiter : ∀ (m : ℕ) (e : E) (i : Fin r), ((τ^[m]) e) i = e ((σ^[m]) i) := by
    intro m
    induction m with
    | zero => intro e i; rfl
    | succ m ih =>
      intro e i
      calc
        _ = ((τ^[m]) (τ e)) i := rfl
        _ = (τ e) ((σ^[m]) i) := ih _ _
        _ = e ((σ^[m + 1]) i) := by simp only [τ, Function.comp_apply, iterate_succ_apply']
  have hτ (e : E) : (τ^[2 ^ k]) e = e := by
    funext i
    rw [hiter, hperiod]
  have halve (u : E → E) (hu : ∀ e, w (u e) = w e) :
      (∑ e : E, if u (u e) = e then w e else 0) =
        ∑ e : E, if u e = e then w e else 0 := by
    let bad : E → Prop := fun e => u (u e) = e ∧ u e ≠ e
    let term : E → MvPolynomial V (ZMod 2) := fun e => if bad e then w e else 0
    let flip : E → E := fun e => if bad e then u e else e
    have next (e : E) (h : bad e) : bad (u e) :=
      ⟨congrArg u h.1, fun he => h.2 (he.symm.trans h.1)⟩
    have cancel : ∑ e : E, term e = 0 := by
      apply Finset.sum_ninvolution flip
      · intro e
        by_cases h : bad e
        · simp only [term, flip, if_pos h, if_pos (next e h), hu, CharTwo.add_self_eq_zero]
        · simp [term, flip, h]
      · intro e
        by_cases h : bad e
        · have hn : flip e ≠ e := by simpa only [flip, if_pos h] using h.2
          simp [hn]
        · have hz : term e = 0 := if_neg h
          simp [hz]
      · simp
      · intro e
        by_cases h : bad e
        · simp only [flip, if_pos h, if_pos (next e h), h.1]
        · simp [flip, h]
    calc
      _ = ∑ e : E, ((if u e = e then w e else 0) + term e) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : u e = e
        · simp [term, bad, h]
        · by_cases hh : u (u e) = e <;> simp [term, bad, h, hh]
      _ = _ := by rw [Finset.sum_add_distrib, cancel, add_zero]
  have cut : ∀ j : ℕ, (∑ e : E, if (τ^[2 ^ j]) e = e then w e else 0) =
      ∑ e : E, if τ e = e then w e else 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simpa only [pow_succ, mul_two, iterate_add_apply] using
        (halve (τ^[2 ^ j]) (invIter τ w hw (2 ^ j))).trans ih
  let β : (Fin q → Bool) → E := fun b => b ∘ ρ
  have hβ : Function.Injective β := by
    intro a b hab
    funext j
    obtain ⟨i, rfl⟩ := honto j
    exact congrFun hab i
  have fixed (e : E) : τ e = e ↔ ∃ b : Fin q → Bool, β b = e := by
    constructor
    · intro he
      let rep : Fin q → Fin r := fun j => Classical.choose (honto j)
      have hr (j : Fin q) : ρ (rep j) = j := Classical.choose_spec (honto j)
      refine ⟨fun j => e (rep j), ?_⟩
      funext i
      obtain ⟨m, hm⟩ := (horbit i (rep (ρ i))).mp (hr _).symm
      exact (congrArg e hm).symm.trans (invIter σ e (fun x => congrFun he x) m i)
    · rintro ⟨b, rfl⟩
      funext i
      change b (ρ (σ i)) = b (ρ i)
      exact congrArg b ((horbit i (σ i)).mpr ⟨1, by simp⟩).symm
  have hfilter : Finset.univ.filter (fun e : E => τ e = e) =
      (Finset.univ : Finset (Fin q → Bool)).image β := by
    ext e
    simpa only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] using fixed e
  calc
    _ = ∑ e : E, if τ e = e then w e else 0 := by simpa [hτ, w] using cut k
    _ = ∑ e ∈ Finset.univ.filter (fun e : E => τ e = e), w e := by rw [Finset.sum_filter]
    _ = ∑ b : Fin q → Bool, w (β b) := by
      rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hβ h)]
    _ = _ := Finset.sum_congr rfl fun b _ => (evRename ρ b p).symm



end Problem
