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

namespace LBMatrix

variable {K I Q S : Type} [Field K] [Fintype I] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]

def dot {H : Type} [Fintype H] (a v : H → K) : K := ∑ h, a h * v h

def unitRow {H : Type} [DecidableEq H] (j h : H) : K := if h = j then 1 else 0

theorem dot_unit {H : Type} [Fintype H] [DecidableEq H] (j : H) (v : H → K) :
    dot (unitRow j) v = v j := by
  classical
  simp [dot, unitRow, ite_mul]

theorem dot_sub {H : Type} [Fintype H] (a b v : H → K) :
    dot (fun j => a j - b j) v = dot a v - dot b v := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_scale {H : Type} [Fintype H] (c : K) (a v : H → K) :
    dot (fun j => c * a j) v = c * dot a v := by
  simp [dot, Finset.mul_sum, mul_assoc]

def KerEq (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) : Prop :=
  (∀ i, dot (O i) v = μ * v (.inl i)) ∧
    ∀ j, v (.inr j) = rt j * dot (L j) v + lp j * dot (R j) v

def mat (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) : Matrix (I ⊕ Q) (I ⊕ Q) K :=
  fun a e => match e with
    | .inl i => O i a - μ * unitRow (.inl i) a
    | .inr j => unitRow (.inr j) a - rt j * L j a - lp j * R j a

theorem mat_kernel (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (lp rt : Q → K) (v : (I ⊕ Q) → K) :
    (mat μ O L R lp rt).transpose.mulVec v = 0 ↔ KerEq μ O L R lp rt v := by
  have hi (i : I) : (mat μ O L R lp rt).transpose.mulVec v (.inl i) =
      dot (O i) v - μ * v (.inl i) := by
    change dot (fun a => O i a - μ * unitRow (.inl i) a) v = _
    rw [dot_sub, dot_scale, dot_unit]
  have hj (j : Q) : (mat μ O L R lp rt).transpose.mulVec v (.inr j) =
      v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v := by
    change dot (fun a => unitRow (.inr j) a - rt j * L j a - lp j * R j a) v = _
    rw [dot_sub, dot_sub, dot_unit, dot_scale, dot_scale]
  constructor
  · intro h
    constructor
    · intro i
      exact sub_eq_zero.mp ((hi i).symm.trans (congrFun h (.inl i)))
    · intro j
      have he : v (.inr j) - rt j * dot (L j) v - lp j * dot (R j) v = 0 :=
        (hj j).symm.trans (congrFun h (.inr j))
      linear_combination he
  · rintro ⟨hI, hQ⟩
    funext a
    cases a with
    | inl i => simp [hi, hI]
    | inr j =>
      rw [hj, hQ]
      change _ = (0 : K)
      ring

theorem fiberMatrices (μ : K) (O : I → (I ⊕ Q) → K) (L R : Q → (I ⊕ Q) → K)
    (left right : S → Q → K)
    (simple : ∀ t v, KerEq μ O L R (left t) (right t) v → v = 0)
    (distinct : ∀ p t : S, p ≠ t →
      ∃ v, v ≠ 0 ∧ KerEq μ O L R (left p) (right t) v) :
    ∃ (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
      (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
      (V : S → (I ⊕ Q) → Q → K),
      (∀ p t a i, M p t a (.inl i) = U t a (.inl i)) ∧
      (∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j)) ∧
      (∀ t, (M t t).det ≠ 0) ∧ (∀ p t, p ≠ t → (M p t).det = 0) := by
  let M (p t : S) := mat μ O L R (left p) (right t)
  refine ⟨M, left, fun t a => Sum.elim (fun i => O i a - μ * unitRow (.inl i) a)
    (fun j => unitRow (.inr j) a - right t j * L j a),
    fun _ a j => -R j a, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro p t a j
    change _ - _ - _ = _ * (-_) + (_ - _)
    ring
  · intro t
    rw [← Matrix.det_transpose]
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    apply sub_eq_zero.mp
    apply simple t
    apply (mat_kernel ..).mp
    change (M t t).transpose.mulVec (x-y) = 0
    rw [Matrix.mulVec_sub, he, sub_self]
  · intro p t hpt
    obtain ⟨v, hv, hker⟩ := distinct p t hpt
    by_contra hd
    apply hv
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := (M p t).transpose)
      (by rwa [Matrix.det_transpose])
    exact (mat_kernel ..).mpr hker

end LBMatrix



end Problem
