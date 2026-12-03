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

namespace RootSplit

abbrev I (n : ℕ) := Fin (n + 1)
abbrev S (n : ℕ) := Option (Option (I n))
abbrev E (n : ℕ) := Option (Option (Fin n))

def tail {n : ℕ} : E n → S n
  | none => none
  | some none => some (some (Fin.last n))
  | some (some i) => some (some i.castSucc)

def head {n : ℕ} : E n → S n
  | none => some (some 0)
  | some none => some none
  | some (some i) => some (some i.succ)

noncomputable def pathPoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (S n × S n) R :=
  ∑ σ : Equiv.Perm (S n), ∏ e : E n, X (σ (tail e), σ (head e))

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

noncomputable def linPath (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (I n × I n) R :=
  ∑ τ : Equiv.Perm (I n), ∏ i : Fin n, X (τ i.castSucc, τ i.succ)

noncomputable def eraseRoot {R : Type} [CommSemiring R] {n : ℕ} :
    Option (I n) × Option (I n) → MvPolynomial (I n × I n) R
  | (some i, some j) => X (i, j)
  | _ => 1

theorem cycle_projects (R : Type) [CommSemiring R] (n : ℕ) :
    aeval eraseRoot (rootedCyclePoly R n) = linPath R n := by
  classical
  simp [rootedCyclePoly, linPath, E, Fintype.prod_option, cycleEdge, eraseRoot]

def optFirst (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim 0 Fin.succ
  invFun := Fin.cases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def optLast (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def bookends (k : ℕ) : Option (Option (Fin k)) ≃ Fin (k+2) :=
  (optLast k).optionCongr.trans (optFirst (k+1))

theorem bookends_tail {n : ℕ} (e : E n) :
    bookends (n+1) (tail e) = (bookends n e).castSucc := by
  rcases e with _ | (_ | i) <;> rfl

theorem bookends_head {n : ℕ} (e : E n) :
    bookends (n+1) (head e) = (bookends n e).succ := by
  rcases e with _ | (_ | i) <;> rfl

#check Equiv.permCongr
#check Equiv.permCongr_apply
#check Equiv.sum_comp
#check Equiv.prod_comp
#check MvPolynomial.totalDegree_finsetSum
#check MvPolynomial.totalDegree_finsetProd
#check MvPolynomial.totalDegree_X
#check MvPolynomial.totalDegree_X_le
#check Equiv.Perm.IsCycle
#check Equiv.Perm.IsCycle.exists_pow_eq
#check Equiv.Perm.IsCycleOn
#check Equiv.Perm.isCycleOn_univ
#check finRotate

theorem split_is_linPath (R : Type) [CommSemiring R] (n : ℕ) :
    rename (Prod.map (bookends (n+1)).symm (bookends (n+1)).symm)
      (linPath R (n+2)) = pathPoly R n := by
  classical
  let b := bookends (n+1)
  let c := bookends n
  let w := fun σ : Equiv.Perm (Fin (n+3)) =>
    ∏ j : Fin (n+2), (X (b.symm (σ j.castSucc), b.symm (σ j.succ)) :
      MvPolynomial (S n × S n) R)
  calc
    _ = ∑ σ, w σ := by simp [linPath, w, b]
    _ = ∑ τ : Equiv.Perm (S n), w (b.permCongr τ) := (b.permCongr.sum_comp w).symm
    _ = pathPoly R n := by
      apply Finset.sum_congr rfl
      intro τ _
      let t := fun j : Fin (n+2) =>
        (X (b.symm ((b.permCongr τ) j.castSucc), b.symm ((b.permCongr τ) j.succ)) :
          MvPolynomial (S n × S n) R)
      calc
        _ = ∏ e : E n, t (c e) := (c.prod_comp t).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro e _
          dsimp only [t, c]
          rw [← bookends_tail, ← bookends_head]
          simp [b, Equiv.permCongr_apply]

end RootSplit



end Problem
