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

open MvPolynomial
open Finset.HasAntidiagonal
noncomputable section

inductive LiftOp (V : Type) (t : ℕ) where
  | var (v : V)
  | scalar
  | add (a b : Fin t)
  | mul (a b : Fin t)

def predGate {s : ℕ} (t : Fin s) (i : Fin t.val) : Fin s :=
  ⟨i.val, i.isLt.trans t.isLt⟩

def LiftOp.positive {k V W : Type} [CommSemiring k] {t : ℕ}
    (o : LiftOp V t) (x : V → W) (h : Fin t → ℕ → MvPolynomial W k)
    (j : ℕ) : MvPolynomial W k :=
  match o with
  | .var v => if j = 1 then X (x v) else 0
  | .scalar => 0
  | .add a b => h a j + h b j
  | .mul a b => ∑ ab ∈ antidiagonal j, h a ab.1 * h b ab.2

def liftLayer {k V W : Type} [CommSemiring k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) : MvPolynomial W k :=
  if j = 0 then X (z t)
  else (o t).positive x (fun i a => liftLayer o x z (predGate t i) a) j
termination_by t.val
decreasing_by exact i.isLt

section TapeDefs
variable {R W : Type} [CommSemiring R]
local notation "Poly" => MvPolynomial W R

def LayerStep (H : Poly → Prop) (q : Poly) : Prop :=
  (∃ v, q = X v) ∨ (∃ c, q = C c) ∨
    (∃ a, H a ∧ ∃ b, H b ∧ q = a+b) ∨ (∃ a, H a ∧ ∃ b, H b ∧ q = a*b)

theorem LayerStep.mono {H G : Poly → Prop} {q : Poly}
    (h : LayerStep H q) (hHG : ∀ p, H p → G p) : LayerStep G q := by
  rcases h with h | h | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, hHG a ha, b, hHG b hb, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hHG a ha, b, hHG b hb, h⟩))

structure LayerTape (W R : Type) [CommSemiring R] where
  len : ℕ
  cell : ℕ → MvPolynomial W R
  ok : ∀ i < len, LayerStep (fun p => ∃ j < i, cell j = p) (cell i)

namespace LayerTape
local notation "Tape" => LayerTape W R

def empty : Tape := ⟨0, fun _ => 0, by simp⟩
def Has (t : Tape) (p : Poly) := ∃ i < t.len, t.cell i = p
def Ext (t u : Tape) (c : ℕ) := (∀ p, t.Has p → u.Has p) ∧ u.len ≤ t.len+c

theorem Ext.refl (t : Tape) : t.Ext t 0 := ⟨fun _ h => h, by simp⟩
theorem Ext.trans {t u v : Tape} {a b : ℕ} (h : t.Ext u a) (g : u.Ext v b) :
    t.Ext v (a+b) :=
  ⟨fun p hp => g.1 p (h.1 p hp), by have := h.2; have := g.2; omega⟩
theorem Ext.mono {t u : Tape} {a b : ℕ} (h : t.Ext u a) (hab : a ≤ b) :
    t.Ext u b := ⟨h.1, by have := h.2; omega⟩

theorem push (t : Tape) (q : Poly) (h : LayerStep t.Has q) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has q := by
  let f (i : ℕ) := if i = t.len then q else t.cell i
  have keep {i : ℕ} (hi : i ≤ t.len) (p : Poly) :
      (∃ j < i, t.cell j = p) → ∃ j < i, f j = p := by
    rintro ⟨j, hj, he⟩
    exact ⟨j, hj, by simpa [f, show j ≠ t.len by omega] using he⟩
  have valid (i : ℕ) (hi : i < t.len+1) :
      LayerStep (fun p => ∃ j < i, f j = p) (f i) := by
    by_cases he : i = t.len
    · subst i
      simpa only [f, if_pos rfl] using h.mono (keep (le_refl _))
    · have hlt : i < t.len := by omega
      simpa only [f, if_neg he] using (t.ok i hlt).mono (keep hlt.le)
  let u : Tape := ⟨t.len+1, f, valid⟩
  refine ⟨u, ⟨?_, le_refl _⟩, t.len, Nat.lt_succ_self _, by simp [u, f]⟩
  rintro p ⟨j, hj, hp⟩
  exact ⟨j, Nat.lt_succ_of_lt hj, by simpa [u, f, hj.ne] using hp⟩

theorem pushX (t : Tape) (v : W) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (X v) :=
  push t _ (Or.inl ⟨v, rfl⟩)

theorem pushZero (t : Tape) : ∃ u : Tape, t.Ext u 1 ∧ u.Has 0 :=
  push t _ (Or.inr (Or.inl ⟨0, by simp⟩))

theorem pushAdd (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a+b) :=
  push t _ (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))

theorem pushMul (t : Tape) {a b : Poly} (ha : t.Has a) (hb : t.Has b) :
    ∃ u : Tape, t.Ext u 1 ∧ u.Has (a*b) :=
  push t _ (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

theorem buildDot {ι : Type} (t : Tape) (s : Finset ι) (a b : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) (hb : ∀ i ∈ s, t.Has (b i)) :
    ∃ u : Tape, t.Ext u (1+2*s.card) ∧ u.Has (∑ i ∈ s, a i*b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨v, hv, hp⟩ := u.pushMul (hu.1 _ (ha i (Finset.mem_insert_self ..)))
      (hu.1 _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨w, hw, hsum⟩ := v.pushAdd hp (hv.1 _ hs)
    refine ⟨w, ((hu.trans hv).trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem buildSum {ι : Type} (t : Tape) (s : Finset ι) (a : ι → Poly)
    (ha : ∀ i ∈ s, t.Has (a i)) :
    ∃ u : Tape, t.Ext u (1+s.card) ∧ u.Has (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.pushZero
  | @insert i s hi ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨w, hw, hsum⟩ := u.pushAdd (hu.1 _ (ha i (Finset.mem_insert_self ..))) hs
    refine ⟨w, (hu.trans hw).mono ?_, by simpa [hi] using hsum⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem loop (t : Tape) (n c : ℕ) (Q : ℕ → Tape → Prop) (h0 : Q 0 t)
    (step : ∀ i < n, ∀ u : Tape, t.Ext u (i*c) → Q i u →
      ∃ v : Tape, u.Ext v c ∧ Q (i+1) v) :
    ∃ u : Tape, t.Ext u (n*c) ∧ Q n u := by
  have aux (i : ℕ) (hi : i ≤ n) : ∃ u : Tape, t.Ext u (i*c) ∧ Q i u := by
    induction i with
    | zero => exact ⟨t, by simpa using Ext.refl t, h0⟩
    | succ i ih =>
      obtain ⟨u, hu, hq⟩ := ih (by omega)
      obtain ⟨v, hv, hr⟩ := step i (by omega) u hu hq
      exact ⟨v, by simpa [Nat.succ_mul] using hu.trans hv, hr⟩
  exact aux n le_rfl

theorem computes {t : Tape} {p : Poly} (hp : t.Has p) {s : ℕ} (hs : t.len ≤ s) :
    Computes p s := by
  let f (i : ℕ) := if i < t.len then t.cell i else 0
  obtain ⟨out, hout, hval⟩ := hp
  refine ⟨f, ?_, out, hout.trans_le hs, by simpa [f, hout] using hval⟩
  intro i _
  by_cases hi : i < t.len
  · rcases t.ok i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩ |
        ⟨a, ⟨j, hj, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩
    · exact Or.inl ⟨v, by simpa [f, hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [f, hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk, by simpa [f,hi,hj.trans hi,hk.trans hi] using hab⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [f, hi]⟩)

end LayerTape
end TapeDefs

section LiftCost
variable {k V W : Type} [CommSemiring k] {s : ℕ}
variable (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
local notation "L" => liftLayer (k := k) o x z
local notation "Tape" => LayerTape W k

theorem buildOneLayer (t : Fin s) (j d : ℕ) (hj : j ≤ d) (u : Tape)
    (old : ∀ a : Fin t.val, ∀ b ≤ d, u.Has (L (predGate t a) b)) :
    ∃ v : Tape, u.Ext v (1+2*(d+1)) ∧ v.Has (L t j) := by
  have one {p : MvPolynomial W k} (h : ∃ v : Tape, u.Ext v 1 ∧ v.Has p) :
      ∃ v : Tape, u.Ext v (1+2*(d+1)) ∧ v.Has p := by
    obtain ⟨v, hv, hp⟩ := h
    exact ⟨v, hv.mono (by omega), hp⟩
  rw [liftLayer]
  split_ifs
  · exact one (u.pushX _)
  cases o t with
  | var v =>
    simp only [LiftOp.positive]
    split_ifs
    · exact one (u.pushX _)
    · exact one u.pushZero
  | scalar => exact one u.pushZero
  | add a b => exact one (u.pushAdd (old a j hj) (old b j hj))
  | mul a b =>
    have bounds (ab : ℕ × ℕ) (h : ab ∈ antidiagonal j) : ab.1 ≤ d ∧ ab.2 ≤ d := by
      have : ab.1 + ab.2 = j := by simpa using h
      omega
    obtain ⟨v, hv, hp⟩ := u.buildDot (antidiagonal j)
      (fun ab => L (predGate t a) ab.1) (fun ab => L (predGate t b) ab.2)
      (fun ab h => old a _ (bounds ab h).1) (fun ab h => old b _ (bounds ab h).2)
    exact ⟨v, hv.mono (by rw [Finset.Nat.card_antidiagonal]; omega), hp⟩

theorem computes_lift_sum (out : Fin s) (d : ℕ) :
    Computes (∑ j ∈ Finset.range (d+1), L out j)
      (s*((d+1)*(1+2*(d+1))) + (1+(d+1))) := by
  let c := 1+2*(d+1)
  let init : Tape := LayerTape.empty
  let Q (n : ℕ) (u : Tape) := ∀ t : Fin s, t.val < n → ∀ j ≤ d, u.Has (L t j)
  have step (i : ℕ) (hi : i < s) (u : Tape) (_ : init.Ext u (i*((d+1)*c))) (hu : Q i u) :
      ∃ v : Tape, u.Ext v ((d+1)*c) ∧ Q (i+1) v := by
    let t : Fin s := ⟨i,hi⟩
    let A (b : ℕ) (v : Tape) := ∀ j < b, v.Has (L t j)
    have next (b : ℕ) (hb : b < d+1) (v : Tape) (hv : u.Ext v (b*c)) (ha : A b v) :
        ∃ w : Tape, v.Ext w c ∧ A (b+1) w := by
      obtain ⟨w, hw, hw'⟩ := buildOneLayer o x z t b d (by omega) v
        (fun a h hle => hv.1 _ (hu (predGate t a) a.isLt h hle))
      refine ⟨w, hw, ?_⟩
      intro j hj
      by_cases h : j = b
      · simpa [h] using hw'
      · exact hw.1 _ (ha j (by omega))
    obtain ⟨v, hv, ha⟩ := u.loop (d+1) c A (by intro j hj; omega) next
    refine ⟨v, hv, ?_⟩
    intro q hq j hj
    by_cases he : q.val < i
    · exact hv.1 _ (hu q he j hj)
    · have heq : q = t := Fin.ext (by change q.val = i; omega)
      subst q
      exact ha j (by omega)
  obtain ⟨u, hu, hq⟩ := init.loop s ((d+1)*c) Q (by intro t ht; omega) step
  obtain ⟨v, hv, hout⟩ := u.buildSum (Finset.range (d+1)) (L out)
    (fun j hj => hq out out.isLt j (by have := Finset.mem_range.mp hj; omega))
  apply LayerTape.computes hout
  simpa [init, LayerTape.empty, c] using (hu.trans hv).2

end LiftCost
end



end Problem
