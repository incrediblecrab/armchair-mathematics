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

theorem head_hits {n : ℕ} (v : S n) (hv : v ≠ none) :
    ∃ e : E n, head e = v := by
  rcases v with _ | (_ | i)
  · exact (hv rfl).elim
  · exact ⟨some none, rfl⟩
  · exact Fin.cases (motive := fun j : I n => ∃ e : E n, head e = some (some j))
      ⟨none, rfl⟩ (fun j => ⟨some (some j), rfl⟩) i

theorem tail_hits {n : ℕ} (v : S n) (hv : v ≠ some none) :
    ∃ e : E n, tail e = v := by
  rcases v with _ | (_ | i)
  · exact ⟨none, rfl⟩
  · exact (hv rfl).elim
  · exact Fin.lastCases (motive := fun j : I n => ∃ e : E n, tail e = some (some j))
      ⟨some none, rfl⟩ (fun j => ⟨some (some j), rfl⟩) i

noncomputable def edgeImage {R : Type} [CommSemiring R] {n : ℕ} :
    S n × S n → MvPolynomial (Option (I n) × Option (I n)) R
  | (none, some (some j)) => X (none, some j)
  | (some (some i), some (some j)) => X (some i, some j)
  | (some (some i), some none) => X (some i, none)
  | _ => 0

noncomputable def pathPoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (S n × S n) R :=
  ∑ σ : Equiv.Perm (S n), ∏ e : E n, X (σ (tail e), σ (head e))

theorem image_weight_zero {R : Type} [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (S n)) (h : σ none ≠ none ∨ σ (some none) ≠ some none) :
    (∏ e : E n, edgeImage (R := R) (σ (tail e), σ (head e))) = 0 := by
  classical
  rcases h with h | h
  · have hn : σ.symm none ≠ none := by
      intro hh
      exact h ((congrArg σ hh).symm.trans (σ.apply_symm_apply none))
    obtain ⟨e, he⟩ := head_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (tail e) with _ | (_ | i) <;> rfl
  · have hn : σ.symm (some none) ≠ some none := by
      intro hh
      exact h ((congrArg σ hh).symm.trans (σ.apply_symm_apply (some none)))
    obtain ⟨e, he⟩ := tail_hits _ hn
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [he, σ.apply_symm_apply]
    rcases σ (head e) with _ | (_ | i) <;> rfl

def extend {n : ℕ} (τ : Equiv.Perm (I n)) : Equiv.Perm (S n) :=
  τ.optionCongr.optionCongr

theorem extend_injective {n : ℕ} : Function.Injective (@extend n) := by
  intro u v huv
  apply Equiv.ext
  intro i
  have h := congrArg (fun p : Equiv.Perm (S n) => p (some (some i))) huv
  exact Option.some.inj (Option.some.inj h)

def internalLabel {n : ℕ} : S n → I n
  | some (some i) => i
  | _ => 0

theorem exists_extend {n : ℕ} (σ : Equiv.Perm (S n))
    (hs : σ none = none) (ht : σ (some none) = some none) :
    ∃ τ : Equiv.Perm (I n), extend τ = σ := by
  let f := fun i : I n => internalLabel (σ (some (some i)))
  have hf (i : I n) : σ (some (some i)) = some (some (f i)) := by
    dsimp only [f]
    cases he : σ (some (some i)) with
    | none =>
      have hh := σ.injective (he.trans hs.symm)
      cases hh
    | some a =>
      cases a with
      | none =>
        have hh := σ.injective (he.trans ht.symm)
        cases hh
      | some j => rfl
  have hi : Function.Injective f := by
    intro i j h
    have hh := σ.injective ((hf i).trans
      ((congrArg (fun t : I n => some (some t)) h).trans (hf j).symm))
    exact Option.some.inj (Option.some.inj hh)
  let τ : Equiv.Perm (I n) := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨τ, ?_⟩
  apply Equiv.ext
  rintro (_ | (_ | i))
  · exact hs.symm
  · exact ht.symm
  · exact (hf i).symm

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

theorem path_projects (R : Type) [CommSemiring R] (n : ℕ) :
    aeval edgeImage (pathPoly R n) = rootedCyclePoly R n := by
  classical
  let w := fun σ : Equiv.Perm (S n) =>
    ∏ e : E n, edgeImage (R := R) (σ (tail e), σ (head e))
  calc
    _ = ∑ σ, w σ := by simp [pathPoly, w]
    _ = ∑ σ ∈ Finset.univ.image (@extend n), w σ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hn
      apply image_weight_zero
      by_contra! h
      obtain ⟨τ, hτ⟩ := exists_extend σ h.1 h.2
      exact hn (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hτ⟩)
    _ = ∑ τ : Equiv.Perm (I n), w (extend τ) := by
      apply Finset.sum_image
      exact fun _ _ _ _ h => extend_injective h
    _ = rootedCyclePoly R n := by
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.prod_congr rfl
      rintro (_ | (_ | i)) _ <;> rfl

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

def IsProjection {R V W : Type} [CommSemiring R] (p : MvPolynomial V R)
    (f : MvPolynomial W R) : Prop :=
  ∃ q : V → MvPolynomial W R,
    (∀ v, (∃ w, q v = X w) ∨ ∃ a : R, q v = C a) ∧ aeval q p = f

theorem eval_after_rename {R U V W : Type} [CommSemiring R]
    (q : V → MvPolynomial W R) (h : U → V) (p : MvPolynomial U R) :
    aeval (q ∘ h) p = aeval q (rename h p) := by
  induction p using MvPolynomial.induction_on <;> simp_all [Function.comp_def]

theorem cut_projection (R : Type) [CommSemiring R] (n : ℕ) :
    IsProjection (linPath R (n+2)) (rootedCyclePoly R n) := by
  let h := Prod.map (bookends (n+1)).symm (bookends (n+1)).symm
  refine ⟨edgeImage ∘ h, ?_, ?_⟩
  · intro v
    change (∃ w, edgeImage (R := R) (h v) = X w) ∨ ∃ a : R, edgeImage (h v) = C a
    rcases h v with ⟨(_ | (_ | i)), (_ | (_ | j))⟩ <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨0, by simp [edgeImage]⟩
  · rw [eval_after_rename]
    change aeval edgeImage (rename (Prod.map (bookends (n+1)).symm (bookends (n+1)).symm)
      (linPath R (n+2))) = _
    rw [split_is_linPath, path_projects]

theorem erase_projection (R : Type) [CommSemiring R] (n : ℕ) :
    IsProjection (rootedCyclePoly R n) (linPath R n) := by
  refine ⟨eraseRoot, ?_, cycle_projects R n⟩
  rintro ⟨(_ | i), (_ | j)⟩ <;>
    first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨1, by simp [eraseRoot]⟩

theorem projection_trans {R U V W : Type} [CommSemiring R]
    {p : MvPolynomial U R} {q : MvPolynomial V R} {t : MvPolynomial W R}
    (hpq : IsProjection p q) (hqt : IsProjection q t) : IsProjection p t := by
  obtain ⟨a, ha, rfl⟩ := hpq
  obtain ⟨b, hb, rfl⟩ := hqt
  refine ⟨fun u => aeval b (a u), ?_, ?_⟩
  · intro u
    rcases ha u with ⟨v, hv⟩ | ⟨c, hc⟩
    · rw [hv, aeval_X]
      exact hb v
    · exact Or.inr ⟨c, by simp [hc]⟩
  · induction p using MvPolynomial.induction_on <;> simp_all

theorem projection_computes {R V W : Type} [CommSemiring R]
    {p : MvPolynomial V R} {t : MvPolynomial W R} {s : ℕ}
    (h : IsProjection p t) (hp : Computes p s) : Computes t s := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => aeval q (l i), ?_, k, hk, congrArg (aeval q) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · rcases hq v with ⟨w, hw⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨w, by simp [hv, hw]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [hv, hc]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

noncomputable def cycleFam (R : Type) [CommSemiring R] : Family R where
  vars n := Option (I n) × Option (I n)
  poly := rootedCyclePoly R

noncomputable def pathFam (R : Type) [CommSemiring R] : Family R where
  vars n := I n × I n
  poly := linPath R

theorem budget_comp (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ c + c) ^ a + a ≤ n ^ b + b := by
  let b := (c+1)*a + (c+1)^a + a
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hsmall : n ^ c ≤ 1 := by simpa using Nat.pow_le_pow_left hn c
    calc
      _ ≤ (1+c)^a + a := by gcongr
      _ ≤ b := by dsimp [b]; rw [Nat.add_comm 1 c]; omega
      _ ≤ _ := Nat.le_add_left _ _
  · have htwo : 2 ≤ n := by omega
    have hc : c ≤ n ^ c := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ]
        have hpos : 0 < n ^ c := pow_pos (by omega) _
        nlinarith
    have hbase : n ^ c + c ≤ n ^ (c+1) := by rw [pow_succ]; nlinarith
    have hexp : (c+1)*a ≤ b := by dsimp [b]; omega
    have ha : a ≤ b := by dsimp [b]; omega
    calc
      _ ≤ (n^(c+1))^a + a := by gcongr
      _ = n^((c+1)*a) + a := by rw [pow_mul]
      _ ≤ n^b + b := by gcongr

def PolyProjects {R : Type} [CommSemiring R] (f g : Family R) : Prop :=
  ∃ (k : ℕ → ℕ) (c : ℕ), ∀ n,
    k n ≤ n ^ c + c ∧ IsProjection (g.poly (k n)) (f.poly n)

theorem polyProjects_trans {R : Type} [CommSemiring R] {f g h : Family R}
    (hfg : PolyProjects f g) (hgh : PolyProjects g h) : PolyProjects f h := by
  obtain ⟨k, c, hk⟩ := hfg
  obtain ⟨l, a, hl⟩ := hgh
  obtain ⟨b, hb⟩ := budget_comp a c
  refine ⟨fun n => l (k n), b, fun n => ⟨?_, projection_trans (hl (k n)).2 (hk n).2⟩⟩
  exact (hl (k n)).1.trans
    ((Nat.add_le_add_right (Nat.pow_le_pow_left (hk n).1 a) a).trans (hb n))

theorem same_projection_targets {R : Type} [CommSemiring R] (f : Family R) :
    PolyProjects f (pathFam R) ↔ PolyProjects f (cycleFam R) := by
  constructor
  · intro h
    apply polyProjects_trans h
    exact ⟨id, 1, fun n => ⟨by simp, erase_projection R n⟩⟩
  · intro h
    apply polyProjects_trans h
    refine ⟨fun n => n+2, 2, fun n => ⟨?_, cut_projection R n⟩⟩
    cases n <;> simp [pow_two, Nat.succ_mul, Nat.mul_succ] <;> omega

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L := fun i => if i < s then l i else 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · exact Or.inl ⟨v, by simpa [L, hi] using h⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, hi] using h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, hi]⟩)

theorem budget_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all
  | succ n => gcongr

theorem vp_of_gate_transfer {R : Type} [CommSemiring R] (f g : Family R)
    (k : ℕ → ℕ) (c : ℕ)
    (hbound : ∀ n, k n ≤ n^c+c ∧ Fintype.card (f.vars n) ≤ n^c+c ∧
      (f.poly n).totalDegree ≤ n^c+c)
    (hgate : ∀ n s, Computes (g.poly (k n)) s → Computes (f.poly n) s)
    (hg : g ∈ VP R) : f ∈ VP R := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := budget_comp a c
  refine ⟨max c b, fun n => ?_⟩
  obtain ⟨hk, hv, hd⟩ := hbound n
  have hc := budget_mono n (le_max_left c b)
  refine ⟨hv.trans hc, hd.trans hc, computes_pad (hgate n _ (ha (k n)).2.2) ?_⟩
  calc
    (k n)^a + a ≤ (n^c+c)^a+a := by gcongr
    _ ≤ n^b+b := hb n
    _ ≤ _ := budget_mono n (le_max_right c b)

theorem weight_degree {R V T J : Type} [CommSemiring R] [Nontrivial R]
    [Fintype T] [Fintype J] (edge : T → J → V) :
    (∑ t : T, ∏ j : J, (X (edge t j) : MvPolynomial V R)).totalDegree ≤
      Fintype.card J := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro t _
  exact (totalDegree_finsetProd _ _).trans (by simp)

theorem square_bound (n : ℕ) : (n+2)*(n+2) ≤ n^9+9 := by
  by_cases h : n ≤ 1
  · interval_cases n <;> decide
  · have hn : n+2 ≤ n^2 := by nlinarith
    calc
      _ ≤ n^2 * n^2 := Nat.mul_le_mul hn hn
      _ = n^4 := by ring
      _ ≤ n^9 := by gcongr <;> omega
      _ ≤ _ := Nat.le_add_right _ _

theorem path_vp_iff_cycle_vp (R : Type) [CommSemiring R] [Nontrivial R] :
    pathFam R ∈ VP R ↔ cycleFam R ∈ VP R := by
  constructor
  · intro hp
    refine vp_of_gate_transfer (cycleFam R) (pathFam R) (fun n => n+2) 9 ?_
      (fun n _ h => projection_computes (cut_projection R n) h) hp
    intro n
    have h := square_bound n
    have hdeg := weight_degree (R := R) (@cycleEdge n)
    simp only [E, Fintype.card_option, Fintype.card_fin] at hdeg
    change n+2 ≤ n^9+9 ∧
      Fintype.card (Option (I n) × Option (I n)) ≤ n^9+9 ∧
      (rootedCyclePoly R n).totalDegree ≤ n^9+9
    simp only [I, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact ⟨by nlinarith, h, hdeg.trans (by nlinarith)⟩
  · intro hc
    refine vp_of_gate_transfer (pathFam R) (cycleFam R) id 9 ?_
      (fun n _ h => projection_computes (erase_projection R n) h) hc
    intro n
    have h := square_bound n
    have hdeg := weight_degree (R := R)
      (fun (τ : Equiv.Perm (I n)) (i : Fin n) => (τ i.castSucc, τ i.succ))
    simp only [Fintype.card_fin] at hdeg
    change n ≤ n^9+9 ∧ Fintype.card (I n × I n) ≤ n^9+9 ∧
      (linPath R n).totalDegree ≤ n^9+9
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    exact ⟨by nlinarith, by nlinarith, hdeg.trans (by nlinarith)⟩

end RootSplit



end Problem
