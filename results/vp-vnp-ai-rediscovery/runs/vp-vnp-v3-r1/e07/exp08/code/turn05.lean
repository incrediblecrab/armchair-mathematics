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

noncomputable section
open Classical

def fcLit {A : Type} [CommRing A] (b : Bool) (x : A) : A := if b then x else 1 - x

def fcBit {A : Type} [CommRing A] (b : Bool) : A := if b then 1 else 0

def fcHit {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b : Fin n → Bool) (y : Fin n → A) : A :=
  ∏ i ∈ s, fcLit (b i) (y i)

def fcRest {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (x y : Fin n → A) : A :=
  ∏ i ∈ Finset.univ \ s, (y i * x i + (1 - y i) * (1 - x i))

def fcScan {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) : List J → A
  | [] => 0
  | j :: js =>
    fcHit (s j) (b j) y * (u j * fcRest (s j) x y) +
      (1 - fcHit (s j) (b j) y) * fcScan s b x u y js

def fcH (R : Type) [CommRing R] {J : Type} {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) :
    MvPolynomial (Fin n ⊕ J) R :=
  ∑ e : Fin n → Bool, fcScan s b (fun i => X (.inl i)) (fun j => X (.inr j))
    (fun i => fcBit (e i)) js

theorem fcScan_sum {A J K : Type} [CommRing A] [Fintype K] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : K → J → A) (y : Fin n → A) (js : List J) :
    fcScan s b x (fun j => ∑ k, u k j) y js = ∑ k, fcScan s b x (u k) y js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp [fcScan, ih, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem fcScan_scale {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) (c : A) :
    fcScan s b x (fun j => c * u j) y js = c * fcScan s b x u y js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih => rw [fcScan, fcScan, ih]; ring

theorem fcScan_basis {A J : Type} [CommRing A] [Fintype J] [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    fcScan s b x u y js =
      ∑ k, u k * fcScan s b x (fun j => if j = k then 1 else 0) y js := by
  calc
    _ = fcScan s b x (fun j => ∑ k, u k * (if j = k then 1 else 0)) y js := by
      simp [mul_ite]
    _ = ∑ k, fcScan s b x (fun j => u k * (if j = k then 1 else 0)) y js :=
      fcScan_sum s b x (fun k j => u k * (if j = k then 1 else 0)) y js
    _ = _ := Finset.sum_congr rfl fun k _ => fcScan_scale s b x _ y js (u k)

theorem fcHit_bits {A : Type} [CommRing A] {n : ℕ}
    (s : Finset (Fin n)) (b e : Fin n → Bool) :
    fcHit s b (fun i => (fcBit (e i) : A)) =
      if ∀ i ∈ s, e i = b i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ s, e i = b i
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    change fcLit (b i) (fcBit (e i) : A) = 1
    rw [h i hi]
    cases b i <;> simp [fcLit, fcBit]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    apply Finset.prod_eq_zero hi
    change fcLit (b i) (fcBit (e i) : A) = 0
    cases he : e i <;> cases hb : b i <;> simp_all [fcLit, fcBit]

def fcPass {J : Type} {n : ℕ} (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (js : List J) (e : Fin n → Bool) : Prop :=
  ∀ j ∈ js, ¬ (∀ i ∈ s j, e i = b j i)

theorem fcRest_empty {A : Type} [CommRing A] {n : ℕ}
    (x : Fin n → A) (e : Fin n → Bool) :
    fcRest ∅ x (fun i => fcBit (e i)) = ∏ i, fcLit (e i) (x i) := by
  unfold fcRest
  rw [Finset.sdiff_empty]
  apply Finset.prod_congr rfl
  intro i _
  change fcBit (e i) * x i + (1 - fcBit (e i)) * (1 - x i) = fcLit (e i) (x i)
  cases e i <;> simp [fcBit, fcLit]

theorem fcScan_tail {A J : Type} [CommRing A] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (e : Fin n → Bool) (js : List J) (last : J)
    (hs : s last = ∅) (ho : u last = 1) (hz : ∀ j ∈ js, u j = 0) :
    fcScan s b x u (fun i => fcBit (e i)) (js ++ [last]) =
      if fcPass s b js e then ∏ i, fcLit (e i) (x i) else 0 := by
  induction js with
  | nil => simp [fcScan, hs, fcHit, ho, fcPass, fcRest_empty]
  | cons j js ih =>
    have hiff : fcPass s b (j :: js) e ↔
        (¬ (∀ i ∈ s j, e i = b j i)) ∧ fcPass s b js e := by simp [fcPass]
    rw [List.cons_append, fcScan, fcHit_bits, hz j (by simp)]
    by_cases hj : ∀ i ∈ s j, e i = b j i
    · rw [if_pos hj, if_neg (fun h => (hiff.mp h).1 hj)]
      simp
    · rw [if_neg hj]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      rw [ih (fun k hk => hz k (List.mem_cons_of_mem _ hk))]
      simp [hiff, hj]

theorem fcLit_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (b : Bool) (x : A) : φ (fcLit b x) = fcLit b (φ x) := by
  cases b <;> simp [fcLit]

theorem fcScan_map {A B J : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool)
    (x : Fin n → A) (u : J → A) (y : Fin n → A) (js : List J) :
    φ (fcScan s b x u y js) =
      fcScan s b (fun i => φ (x i)) (fun j => φ (u j)) (fun i => φ (y i)) js := by
  induction js with
  | nil => simp [fcScan]
  | cons j js ih =>
    simp only [fcScan, fcHit, fcRest, map_add, map_mul, map_prod, fcLit_map,
      map_sub, map_one, ih]

theorem fcH_tail (R : Type) [CommRing R] {J : Type} [DecidableEq J] {n : ℕ}
    (s : J → Finset (Fin n)) (b : J → Fin n → Bool) (js : List J) (last : J)
    (hs : s last = ∅) (hfresh : last ∉ js) :
    aeval (Sum.elim (X : Fin n → MvPolynomial (Fin n) R)
      (fun j => if j = last then 1 else 0)) (fcH R s b (js ++ [last])) =
      ∑ e : Fin n → Bool, if fcPass s b js e then ∏ i, fcLit (e i) (X i) else 0 := by
  let U : J → MvPolynomial (Fin n) R := fun j => if j = last then 1 else 0
  let φ : MvPolynomial (Fin n ⊕ J) R →ₐ[R] MvPolynomial (Fin n) R := aeval (Sum.elim X U)
  change φ (fcH R s b (js ++ [last])) = _
  unfold fcH
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = fcScan s b X U (fun i => fcBit (e i)) (js ++ [last]) := by
      simpa [φ, fcBit, apply_ite] using fcScan_map φ.toRingHom s b
        (fun i => X (.inl i)) (fun j => X (.inr j)) (fun i => fcBit (e i)) (js ++ [last])
    _ = _ := fcScan_tail s b X U e js last hs (by simp [U])
      (fun j hj => if_neg (fun he => hfresh (he ▸ hj)))

end



end Problem
