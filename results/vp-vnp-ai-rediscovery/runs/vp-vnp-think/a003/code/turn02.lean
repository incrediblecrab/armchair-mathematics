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

theorem computes_boolSum_of_witness_multilinear
    {F V : Type} [Field F] [Fintype V] (h₂ : (2 : F) ≠ 0)
    {r s : ℕ} (p : MvPolynomial (V ⊕ Fin r) F) (hc : Computes p s)
    (hm : ∀ d ∈ p.support, ∀ i : Fin r, d (.inr i) ≤ 1) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) p)
      (s + 2) := by
  classical
  let bit (b : Bool) : MvPolynomial V F := if b then 1 else 0
  let two : MvPolynomial V F := C (2 : F)
  let half : MvPolynomial V F := C ((2 : F)⁻¹)
  let ev (w : Fin r → MvPolynomial V F) :
      MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim (X : V → MvPolynomial V F) w)
  let mid := ev (fun _ => half)
  have hunit : two * half = 1 := by
    change C (2 : F) * C ((2 : F)⁻¹) = (1 : MvPolynomial V F)
    rw [← map_mul, mul_inv_cancel₀ h₂, map_one]
  have moment (j : ℕ) (hj : j ≤ 1) :
      (∑ b : Bool, bit b ^ j) = two * half ^ j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · norm_num [bit, two, Fintype.sum_bool] <;>
        rw [show (2 : F) = 1 + 1 by norm_num, map_add, map_one] <;> norm_num
    · simp [bit, hunit]
  let base (d : (V ⊕ Fin r) →₀ ℕ) (c : F) : MvPolynomial V F :=
    C c * ∏ v : V, (X v : MvPolynomial V F) ^ d (.inl v)
  have eval_m (d : (V ⊕ Fin r) →₀ ℕ) (c : F) (w : Fin r → MvPolynomial V F) :
      ev w (monomial d c) = base d c * ∏ i, w i ^ d (.inr i) := by
    have full (z : V ⊕ Fin r → MvPolynomial V F) :
        d.prod (fun j k => z j ^ k) = ∏ j, z j ^ d j := by
      change (∏ j ∈ d.support, z j ^ d j) = ∏ j, z j ^ d j
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : d j = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hj
      rw [hz, pow_zero]
    dsimp only [ev]
    rw [aeval_monomial, full, Fintype.prod_sum_type]
    exact (mul_assoc _ _ _).symm
  have distribute (k : ℕ) (u : Fin k → Bool → MvPolynomial V F) :
      (∑ e : Fin k → Bool, ∏ i, u i (e i)) = ∏ i, ∑ b : Bool, u i b := by
    first
    | exact (Fintype.prod_sum u).symm
    | symm
      simpa using (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool)) u)
    | induction k with
      | zero => simp
      | succ k ih =>
        let q : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun t => Fin.cons t.1 t.2
            invFun := fun e => (e 0, fun i => e i.succ)
            left_inv := by rintro ⟨b, e⟩; rfl
            right_inv := by
              intro e
              funext i
              refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
        calc
          _ = ∑ t : Bool × (Fin k → Bool), ∏ i, u i (Fin.cons t.1 t.2 i) :=
            (q.sum_comp (fun e => ∏ i, u i (e i))).symm
          _ = ∑ b : Bool, u 0 b * ∑ e : Fin k → Bool, ∏ i, u i.succ (e i) := by
            simp only [Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.cons_zero,
              Fin.cons_succ, Finset.mul_sum]
          _ = _ := by
            rw [ih (fun i => u i.succ), ← Finset.sum_mul, Fin.prod_univ_succ]
  have sum_m (d : (V ⊕ Fin r) →₀ ℕ) (c : F) (hd : ∀ i : Fin r, d (.inr i) ≤ 1) :
      (∑ e : Fin r → Bool, ev (fun i => bit (e i)) (monomial d c)) =
        two ^ r * mid (monomial d c) := by
    calc
      _ = base d c * ∑ e : Fin r → Bool, ∏ i, bit (e i) ^ d (.inr i) := by
        simp only [eval_m, Finset.mul_sum]
      _ = base d c * ∏ i : Fin r, ∑ b : Bool, bit b ^ d (.inr i) :=
        congrArg (fun z => base d c * z) (distribute r (fun i b => bit b ^ d (.inr i)))
      _ = base d c * ∏ i : Fin r, (two * half ^ d (.inr i)) :=
        congrArg (fun z => base d c * z) (Finset.prod_congr rfl fun i _ => moment _ (hd i))
      _ = two ^ r * mid (monomial d c) := by
        simp only [mid, eval_m, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin] <;> ac_rfl
  have expand (w : Fin r → MvPolynomial V F) :
      ev w p = ∑ d ∈ p.support, ev w (monomial d (p.coeff d)) := by
    rw [← map_sum]
    exact congrArg (ev w) p.as_sum
  have hsum : (∑ e : Fin r → Bool, ev (fun i => bit (e i)) p) = two ^ r * mid p := by
    calc
      _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support,
          ev (fun i => bit (e i)) (monomial d (p.coeff d)) :=
        Finset.sum_congr rfl fun e _ => expand _
      _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool,
          ev (fun i => bit (e i)) (monomial d (p.coeff d)) := Finset.sum_comm
      _ = ∑ d ∈ p.support, two ^ r * mid (monomial d (p.coeff d)) :=
        Finset.sum_congr rfl fun d hd => sum_m d _ (hm d hd)
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (fun z => two ^ r * z) (expand (fun _ => half)).symm
  have hmid : Computes (mid p) s := by
    obtain ⟨l, hl, k, hk, hout⟩ := hc
    refine ⟨fun t => mid (l t), ?_, k, hk, congrArg mid hout⟩
    intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
    · rcases v with v | i
      · exact Or.inl ⟨v, by simp [hv, mid, ev]⟩
      · exact Or.inr (Or.inl ⟨(2 : F)⁻¹, by simp [hv, mid, ev, half]⟩)
    · exact Or.inr (Or.inl ⟨a, by simp [ha, mid, ev]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))
  change Computes (∑ e : Fin r → Bool, ev (fun i => bit (e i)) p) (s + 2)
  rw [hsum]
  obtain ⟨l, hl, k, hk, hout⟩ := hmid
  let L (t : ℕ) : MvPolynomial V F :=
    if t < s then l t else if t = s then two ^ r else two ^ r * mid p
  have old (t : ℕ) (ht : t < s) : L t = l t := by simp [L, ht]
  have atS : L s = two ^ r := by simp [L]
  have last : L (s + 1) = two ^ r * mid p := by simp [L]
  refine ⟨L, ?_, s + 1, by omega, last⟩
  intro t ht
  by_cases hlt : t < s
  · rw [old t hlt]
    rcases hl t hlt with hv | ha | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa only [old i (hi.trans hlt), old j (hj.trans hlt)] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa only [old i (hi.trans hlt), old j (hj.trans hlt)] using h⟩))
  · by_cases he : t = s
    · subst t
      exact Or.inr (Or.inl ⟨(2 : F) ^ r, by rw [atS, map_pow]⟩)
    · have he' : t = s + 1 := by omega
      subst t
      exact Or.inr (Or.inr (Or.inr ⟨s, by omega, k, by omega, by
        rw [last, atS, old k hk, hout]⟩))



end Problem
