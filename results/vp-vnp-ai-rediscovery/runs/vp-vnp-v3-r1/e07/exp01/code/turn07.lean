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

abbrev TrInst (V : Type) (t : ℕ) := Option V ⊕ (Bool × Fin t × Fin t)

noncomputable def trEval {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → MvPolynomial V R) : MvPolynomial V R :=
  match u with
  | .inl none => C a
  | .inl (some x) => X x
  | .inr (false,i,j) => v i + v j
  | .inr (true,i,j) => v i * v j

noncomputable def trRhs {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ) : R := by
  classical
  exact match u with
  | .inl none => if 0 = m then a else 0
  | .inl (some x) => if Finsupp.single x 1 = m then 1 else 0
  | .inr (false,i,j) => v i m + v j m
  | .inr (true,i,j) =>
    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, v i ab.1 * v j ab.2

theorem trEval_coeff {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v : Fin t → MvPolynomial V R) (m : V →₀ ℕ) :
    (trEval u a v).coeff m = trRhs u a (fun i n => (v i).coeff n) m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · simp [trEval, trRhs, coeff_C]
  · simp [trEval, trRhs, coeff_X]
  · cases b <;> simp [trEval, trRhs, coeff_mul]

theorem trRhs_map {R S V : Type} [CommSemiring R] [CommSemiring S] {t : ℕ}
    (f : R →+* S) (u : TrInst V t) (a : R) (v : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ) :
    f (trRhs u a v m) = trRhs u (f a) (fun i n => f (v i n)) m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · by_cases h : 0 = m <;> simp [trRhs, h]
  · by_cases h : Finsupp.single x 1 = m <;> simp [trRhs, h]
  · cases b <;> simp [trRhs, map_sum]

theorem trRhs_congr {R V : Type} [CommSemiring R] {t : ℕ} (u : TrInst V t)
    (a : R) (v w : Fin t → (V →₀ ℕ) → R) (m : V →₀ ℕ)
    (h : ∀ i n, Finsupp.degree n ≤ Finsupp.degree m → v i n = w i n) :
    trRhs u a v m = trRhs u a w m := by
  classical
  rcases u with (_ | x) | ⟨b,i,j⟩
  · rfl
  · rfl
  · cases b with
    | false => simp [trRhs, h _ _ le_rfl]
    | true =>
      apply Finset.sum_congr rfl
      intro ab hab
      have he : ab.1 + ab.2 = m := by simpa using hab
      have hd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree m := by
        simpa using congrArg (fun x : V →₀ ℕ => Finsupp.degree x) he
      rw [h i _ (by omega), h j _ (by omega)]

def trLegal {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R) (i : ℕ)
    (p : MvPolynomial V R) : Prop :=
  (∃ x, p = X x) ∨ (∃ a, p = C a) ∨ (∃ j < i, ∃ k < i, p = l j + l k) ∨
    (∃ j < i, ∃ k < i, p = l j * l k)

theorem trLegal_iff {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R)
    (i : ℕ) (p : MvPolynomial V R) :
    trLegal l i p ↔ ∃ a : R, ∃ u : TrInst V i, p = trEval u a (fun j => l j.val) := by
  constructor
  · rintro (⟨x,h⟩ | ⟨a,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩)
    · exact ⟨0, .inl (some x), h⟩
    · exact ⟨a, .inl none, h⟩
    · exact ⟨0, .inr (false,⟨j,hj⟩,⟨k,hk⟩), h⟩
    · exact ⟨0, .inr (true,⟨j,hj⟩,⟨k,hk⟩), h⟩
  · rintro ⟨a,u,h⟩
    rcases u with (_ | x) | ⟨b,j,k⟩
    · exact Or.inr (Or.inl ⟨a,h⟩)
    · exact Or.inl ⟨x,h⟩
    · cases b with
      | false => exact Or.inr (Or.inr (Or.inl ⟨j.val,j.isLt,k.val,k.isLt,h⟩))
      | true => exact Or.inr (Or.inr (Or.inr ⟨j.val,j.isLt,k.val,k.isLt,h⟩))

noncomputable def trGate {R V : Type} [CommSemiring R] (u : ∀ i, TrInst V i)
    (a : ℕ → R) (i : ℕ) : MvPolynomial V R :=
  trEval (u i) (a i) (fun j => trGate u a j.val)
termination_by i
decreasing_by exact j.isLt

def trPrev {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s := ⟨j.val,j.isLt.trans i.isLt⟩

def TrAccept {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s d : ℕ) : Prop :=
  ∃ (z : Fin s → (V →₀ ℕ) → R) (a : Fin s → R),
    (∀ i, ∃ u : TrInst V i.val, ∀ m, Finsupp.degree m ≤ d →
      z i m = trRhs u (a i) (fun j => z (trPrev i j)) m) ∧
    ∃ o, ∀ m, Finsupp.degree m ≤ d → z o m = p.coeff m

def TrFit {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s d : ℕ) : Prop :=
  ∃ q : MvPolynomial V R, Computes q s ∧
    ∀ m, Finsupp.degree m ≤ d → q.coeff m = p.coeff m

theorem trAccept_iff {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s d : ℕ) :
    TrAccept p s d ↔ TrFit p s d := by
  classical
  constructor
  · rintro ⟨z,a,hs,o,ho⟩
    choose ops hops using hs
    let u (i : ℕ) : TrInst V i := if h : i < s then ops ⟨i,h⟩ else .inl none
    let sc (i : ℕ) : R := if h : i < s then a ⟨i,h⟩ else 0
    let l := trGate u sc
    have gate (i : Fin s) : l i.val = trEval (ops i) (a i) (fun j => l j.val) := by
      change trGate u sc i.val = _
      rw [trGate]
      simp [u, sc, i.isLt, l]
    have coeffOk (t : ℕ) (ht : t < s) : ∀ m, Finsupp.degree m ≤ d →
        (l t).coeff m = z ⟨t,ht⟩ m := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro m hm
        let i : Fin s := ⟨t,ht⟩
        change (l i.val).coeff m = z i m
        rw [gate i, trEval_coeff, hops i m hm]
        apply trRhs_congr
        intro j n hn
        exact ih j.val j.isLt (j.isLt.trans ht) n (hn.trans hm)
    refine ⟨l o.val, ⟨l, ?_, o.val, o.isLt, rfl⟩, fun m hm =>
      (coeffOk o.val o.isLt m hm).trans (ho m hm)⟩
    intro i hi
    exact (trLegal_iff l i (l i)).mpr ⟨a ⟨i,hi⟩, ops ⟨i,hi⟩, gate ⟨i,hi⟩⟩
  · rintro ⟨q, ⟨l,hl,o,ho,he⟩, hout⟩
    have spec (i : Fin s) := (trLegal_iff l i.val (l i.val)).mp (hl i.val i.isLt)
    choose a u hu using spec
    refine ⟨fun i m => (l i.val).coeff m, a, ?_, ⟨o,ho⟩, ?_⟩
    · intro i
      refine ⟨u i, fun m _ => ?_⟩
      exact (congrArg (fun v : MvPolynomial V R => v.coeff m) (hu i)).trans
        (trEval_coeff _ _ _ _)
    · intro m hm
      simpa only [he] using hout m hm

inductive TrSlot (V : Type) (s : ℕ) where
  | value (i : Fin s) (m : V →₀ ℕ)
  | scalar (i : Fin s)
  | sel (i : Fin s) (u : TrInst V i.val)
  | aux (i : Fin s) (u : TrInst V i.val) (m : V →₀ ℕ)
  | outSel (i : Fin s)

inductive TrLaw (V : Type) (s d : ℕ) where
  | norm (i : Fin s)
  | work (i : Fin s) (u : TrInst V i.val) (m : V →₀ ℕ) (hm : Finsupp.degree m ≤ d)
  | wire (i : Fin s) (u : TrInst V i.val) (m : V →₀ ℕ) (hm : Finsupp.degree m ≤ d)
  | outNorm
  | readout (i : Fin s) (m : V →₀ ℕ) (hm : Finsupp.degree m ≤ d)

noncomputable def trErr {R V : Type} [CommRing R] [Fintype V] {s d : ℕ}
    (v : TrSlot V s → R) (c : (V →₀ ℕ) → R) (L : TrLaw V s d) : R := by
  classical
  exact match L with
  | .norm i => (∑ u : TrInst V i.val, v (.sel i u)) - 1
  | .work i u m _ => v (.aux i u m) -
      trRhs u (v (.scalar i)) (fun j n => v (.value (trPrev i j) n)) m
  | .wire i u m _ => v (.sel i u) * (v (.value i m) - v (.aux i u m))
  | .outNorm => (∑ i, v (.outSel i)) - 1
  | .readout i m _ => v (.outSel i) * (v (.value i m) - c m)

theorem trErr_map {R S V : Type} [CommRing R] [CommRing S] [Fintype V] {s d : ℕ}
    (f : R →+* S) (v : TrSlot V s → R) (c : (V →₀ ℕ) → R) (L : TrLaw V s d) :
    f (trErr v c L) = trErr (fun x => f (v x)) (fun m => f (c m)) L := by
  classical
  cases L <;> simp [trErr, trRhs_map, map_sum]

theorem trErr_iff {F V : Type} [Field F] [Fintype V] (p : MvPolynomial V F) (s d : ℕ) :
    (∃ v : TrSlot V s → F, ∀ L : TrLaw V s d, trErr v p.coeff L = 0) ↔
      TrAccept p s d := by
  classical
  have nz {ι : Type} [Fintype ι] (g : ι → F) (h : ∑ i, g i = 1) : ∃ i, g i ≠ 0 := by
    by_contra! he
    simp [he] at h
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i m => v (.value i m), fun i => v (.scalar i), ?_, ?_⟩
    · intro i
      obtain ⟨u,hu⟩ := nz (fun u => v (.sel i u)) (sub_eq_zero.mp (hv (.norm i)))
      refine ⟨u, fun m hm => ?_⟩
      have h := (mul_eq_zero.mp (hv (.wire i u m hm))).resolve_left hu
      exact (sub_eq_zero.mp h).trans (sub_eq_zero.mp (hv (.work i u m hm)))
    · obtain ⟨o,ho⟩ := nz (fun i => v (.outSel i)) (sub_eq_zero.mp (hv .outNorm))
      exact ⟨o, fun m hm => sub_eq_zero.mp
        ((mul_eq_zero.mp (hv (.readout o m hm))).resolve_left ho)⟩
  · rintro ⟨z,a,hs,o,ho⟩
    choose u hu using hs
    let v : TrSlot V s → F
      | .value i m => z i m
      | .scalar i => a i
      | .sel i w => if w = u i then 1 else 0
      | .aux i w m => trRhs w (a i) (fun j => z (trPrev i j)) m
      | .outSel i => if i = o then 1 else 0
    refine ⟨v, ?_⟩
    intro L
    cases L with
    | norm i => simp [trErr, v]
    | work i w m hm => simp [trErr, v]
    | wire i w m hm =>
      by_cases h : w = u i
      · subst w; simp [trErr, v, hu i m hm]
      · simp [trErr, v, h]
    | outNorm => simp [trErr, v]
    | readout i m hm =>
      by_cases h : i = o
      · subst i; simp [trErr, v, ho m hm]
      · simp [trErr, v, h]

theorem trFiniteCert {A J : Type} [CommRing A] (e : J → A) :
    (¬ ∃ (F : Type) (_ : Field F) (f : A →+* F), ∀ j, f (e j) = 0) ↔
      ∃ E : Finset A, (E : Set A) ⊆ Set.range e ∧ (1 : A) ∈ Ideal.span (E : Set A) := by
  classical
  constructor
  · intro hn
    let I := Ideal.span (Set.range e)
    have ht : I = ⊤ := by
      by_contra h
      obtain ⟨M, hmax, hle⟩ := Ideal.exists_le_maximal I h
      letI : M.IsMaximal := hmax
      letI : Field (A ⧸ M) := Ideal.Quotient.field M
      apply hn
      exact ⟨A ⧸ M, inferInstance, Ideal.Quotient.mk M, fun j =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_range_self j)))⟩
    have h1 : (1 : A) ∈ Ideal.span (Set.range e) := by
      change (1 : A) ∈ I
      rw [ht]
      trivial
    exact Submodule.mem_span_finite_of_mem_span h1
  · rintro ⟨E,hE,h1⟩ ⟨F,inst,f,hf⟩
    letI : Field F := inst
    have hker : Ideal.span (E : Set A) ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      intro z hz
      obtain ⟨j,rfl⟩ := hE hz
      exact hf j
    have h := hker h1
    change f 1 = 0 at h
    simp at h

noncomputable def trSpecial (T : Family ℤ) (F : Type) [CommRing F] : Family F where
  vars := T.vars
  fin := T.fin
  poly n := MvPolynomial.map (Int.castRingHom F) (T.poly n)

abbrev TrJointSlot (T : Family ℤ) (s : ℕ → ℕ) := (n : ℕ) × TrSlot (T.vars n) (s n)
abbrev TrJointRing (T : Family ℤ) (s : ℕ → ℕ) := MvPolynomial (TrJointSlot T s) ℤ
abbrev TrJointLaw (T : Family ℤ) (s d : ℕ → ℕ) := (n : ℕ) × TrLaw (T.vars n) (s n) (d n)

noncomputable def trJointPoly (T : Family ℤ) (s d : ℕ → ℕ) (j : TrJointLaw T s d) :
    TrJointRing T s :=
  trErr (fun x => X (⟨j.1,x⟩ : TrJointSlot T s)) (fun m => C ((T.poly j.1).coeff m)) j.2

theorem trJointPool (T : Family ℤ) (s d : ℕ → ℕ) (F : Type) [Field F] :
    (∃ f : TrJointRing T s →+* F, ∀ j, f (trJointPoly T s d j) = 0) ↔
      ∀ n, TrFit ((trSpecial T F).poly n) (s n) (d n) := by
  classical
  constructor
  · rintro ⟨f,h⟩ n
    apply (trAccept_iff _ _ _).mp
    apply (trErr_iff _ _ _).mp
    have hc : f.comp (C : ℤ →+* TrJointRing T s) = Int.castRingHom F := Subsingleton.elim _ _
    have hC (z : ℤ) : f (C z) = (Int.castRingHom F) z := DFunLike.congr_fun hc z
    refine ⟨fun x => f (X (⟨n,x⟩ : TrJointSlot T s)), fun L => ?_⟩
    have e := h ⟨n,L⟩
    change f (trErr (fun x : TrSlot (T.vars n) (s n) => X (⟨n,x⟩ : TrJointSlot T s))
      (fun m => C ((T.poly n).coeff m)) L) = 0 at e
    rw [trErr_map] at e
    simpa only [trSpecial, MvPolynomial.coeff_map, hC] using e
  · intro h
    have sol (n : ℕ) := (trErr_iff _ _ _).mpr ((trAccept_iff _ _ _).mpr (h n))
    choose v hv using sol
    let point (x : TrJointSlot T s) : F := v x.1 x.2
    let f : TrJointRing T s →+* F := eval₂Hom (Int.castRingHom F) point
    have hX (x : TrJointSlot T s) : f (X x) = point x := by
      change eval₂ (Int.castRingHom F) point (X x) = point x
      simp
    have hC (z : ℤ) : f (C z) = (Int.castRingHom F) z := eval₂Hom_C _ _ _
    refine ⟨f, ?_⟩
    rintro ⟨n,L⟩
    unfold trJointPoly
    rw [trErr_map]
    simpa only [hX, hC, point, trSpecial, MvPolynomial.coeff_map] using hv n L

def TrCert (T : Family ℤ) (s d : ℕ → ℕ) : Prop :=
  ∃ E : Finset (TrJointRing T s), (E : Set _) ⊆ Set.range (trJointPoly T s d) ∧
    (1 : TrJointRing T s) ∈ Ideal.span (E : Set _)

theorem trJointCert (T : Family ℤ) (s d : ℕ → ℕ) :
    (¬ ∃ (F : Type) (_ : Field F), ∀ n, TrFit ((trSpecial T F).poly n) (s n) (d n)) ↔
      TrCert T s d := by
  refine Iff.trans (not_congr ?_) (trFiniteCert (trJointPoly T s d))
  constructor
  · rintro ⟨F,inst,h⟩
    letI : Field F := inst
    obtain ⟨f,hf⟩ := (trJointPool T s d F).mpr h
    exact ⟨F,inst,f,hf⟩
  · rintro ⟨F,inst,f,hf⟩
    letI : Field F := inst
    exact ⟨F,inst,(trJointPool T s d F).mp ⟨f,hf⟩⟩

theorem trPad {R V : Type} [CommSemiring R] {p : MvPolynomial V R} {s t : ℕ}
    (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l,hl,k,hk,ho⟩ := hp
  let v i := if i < s then l i else 0
  refine ⟨v, ?_, k, lt_of_lt_of_le hk hst, by simp [v,hk,ho]⟩
  intro i _
  by_cases hi : i < s
  · have hs := (trLegal_iff l i (l i)).mp (hl i hi)
    obtain ⟨a,u,hu⟩ := hs
    apply (trLegal_iff v i (v i)).mpr
    exact ⟨a,u,by simpa [v,hi,fun j : Fin i => j.isLt.trans hi] using hu⟩
  · exact Or.inr (Or.inl ⟨0, by simp [v,hi]⟩)

theorem trBudgetMono {a b : ℕ} (h : a ≤ b) (n : ℕ) : n^a+a ≤ n^b+b := by
  cases n with
  | zero =>
    cases a with
    | zero => cases b <;> simp
    | succ a => cases b with
                | zero => omega
                | succ b => simpa using h
  | succ n => gcongr <;> omega

theorem trBudgetDom (a : ℕ) : ∃ b : ℕ, ∀ n : ℕ,
    (n^a+a)*(n^a+a+1)^2+(n^a+a) ≤ n^b+b := by
  let B := (1+a)*(1+a+1)^2+(1+a)
  let k := (a+1)*3
  let b := max B (k+1)
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hu : n^a ≤ 1 := calc
      n^a ≤ 1^a := by gcongr
      _ = 1 := one_pow _
    have hB : (n^a+a)*(n^a+a+1)^2+(n^a+a) ≤ B := by
      dsimp [B]
      gcongr
    have hb : B ≤ b := le_max_left _ _
    omega
  · have hn' : 2 ≤ n := by omega
    have grow (j : ℕ) : j+1 ≤ n^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hh := Nat.mul_le_mul_left (n^j) hn'
        omega
    have x : n^a+a+1 ≤ n^(a+1) := by
      rw [pow_succ]
      have hh := Nat.mul_le_mul_left (n^a) hn'
      have hg := grow a
      omega
    have y : n^a+a ≤ n^(a+1) := by omega
    have prod : (n^a+a)*(n^a+a+1)^2 ≤ n^k := calc
      _ ≤ n^(a+1)*(n^(a+1))^2 := by gcongr
      _ = n^k := by dsimp [k]; rw [pow_mul]; ring
    have small : n^(a+1) ≤ n^k := by dsimp [k]; gcongr <;> omega
    have su : (n^a+a)*(n^a+a+1)^2+(n^a+a) ≤ n^(k+1) := by
      rw [pow_succ]
      have hh := Nat.mul_le_mul_left (n^k) hn'
      omega
    have hkb : k+1 ≤ b := le_max_right _ _
    have hh : n^(k+1) ≤ n^b := by gcongr <;> omega
    omega

theorem trFitVP {F : Type} [Field F] (T : Family F) (d : ℕ → ℕ) (a : ℕ)
    (hb : ∀ n, Fintype.card (T.vars n) ≤ n^a+a ∧
      (T.poly n).totalDegree ≤ d n ∧ d n ≤ n^a+a)
    (cut : ∀ n s, TrFit (T.poly n) s (d n) → Computes (T.poly n) (s*(d n+1)^2+d n)) :
    T ∈ VP F ↔ ∃ b : ℕ, ∀ n, TrFit (T.poly n) (n^b+b) (d n) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b, fun n => ⟨T.poly n, (h n).2.2, fun _ _ => rfl⟩⟩
  · rintro ⟨b,h⟩
    let m := max a b
    obtain ⟨e,he⟩ := trBudgetDom m
    refine ⟨e, fun n => ?_⟩
    have ha := trBudgetMono (show a ≤ m from le_max_left _ _) n
    have hbm := trBudgetMono (show b ≤ m from le_max_right _ _) n
    obtain ⟨hc,hd,hu⟩ := hb n
    have hdm : d n ≤ n^m+m := hu.trans ha
    have co : (n^b+b)*(d n+1)^2+d n ≤ (n^m+m)*(n^m+m+1)^2+(n^m+m) := by
      gcongr
    have hm : n^m+m ≤ n^e+e := by have H := he n; omega
    exact ⟨hc.trans (ha.trans hm), hd.trans (hdm.trans hm),
      trPad (cut n _ (h n)) (co.trans (he n))⟩

theorem trTemplateCert (T : Family ℤ) (d : ℕ → ℕ) (a : ℕ)
    (hb : ∀ (F : Type) [Field F] n, Fintype.card (T.vars n) ≤ n^a+a ∧
      ((trSpecial T F).poly n).totalDegree ≤ d n ∧ d n ≤ n^a+a)
    (cut : ∀ (F : Type) [Field F] {V : Type} {p q : MvPolynomial V F} {s D : ℕ},
      Computes q s → p.totalDegree ≤ D →
      (∀ m : V →₀ ℕ, Finsupp.degree m ≤ D → q.coeff m = p.coeff m) →
      Computes p (s*(D+1)^2+D)) :
    (∀ (F : Type) [Field F], trSpecial T F ∉ VP F) ↔
      ∀ b : ℕ, TrCert T (fun n => n^b+b) d := by
  have fit (F : Type) [Field F] := trFitVP (trSpecial T F) d a (hb F)
    (fun n s ⟨q,hq,h⟩ => cut F hq (hb F n).2.1 h)
  constructor
  · intro h b
    apply (trJointCert _ _ _).mp
    rintro ⟨F,inst,H⟩
    letI : Field F := inst
    exact h F ((fit F).mpr ⟨b,H⟩)
  · intro h F inst hf
    obtain ⟨b,H⟩ := (fit F).mp hf
    exact (trJointCert _ _ _).mpr (h b) ⟨F,inst,H⟩



end Problem
