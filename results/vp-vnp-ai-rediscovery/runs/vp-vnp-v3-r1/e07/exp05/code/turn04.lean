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

inductive CutSlice (I F : Type) where
  | x (a : I → F) (b : I → I → F)
  | y (a : I → F) (b : I → I → F)
  | z (a : I → F) (b : I → I → F)

namespace CutSlice
variable {I F : Type} [Field F]

def val : CutSlice I F → I → I → I → F
  | .x a b, i, j, k => a i * b j k
  | .y a b, i, j, k => a j * b k i
  | .z a b, i, j, k => a k * b i j

def rot : CutSlice I F → CutSlice I F
  | .x a b => .z a b
  | .y a b => .x a b
  | .z a b => .y a b

theorem val_rot (t : CutSlice I F) (i j k : I) :
    t.rot.val i j k = t.val k i j := by cases t <;> rfl

def peel {J : Type} (u : J → I) (p : I) (c : J → F) : CutSlice I F → CutSlice J F
  | .x a b => .x (fun i => a (u i) - c i * a p) (fun j k => b (u j) (u k))
  | .y a b => .y (fun j => a (u j)) (fun k i => b (u k) (u i) - c i * b (u k) p)
  | .z a b => .z (fun k => a (u k)) (fun i j => b (u i) (u j) - c i * b p (u j))

theorem val_peel {J : Type} (u : J → I) (p : I) (c : J → F) (t : CutSlice I F) (i j k : J) :
    (peel u p c t).val i j k = t.val (u i) (u j) (u k) - c i * t.val p (u j) (u k) := by
  cases t <;> simp only [peel, val] <;> ring

def tot (ts : List (CutSlice I F)) (i j k : I) : F :=
  (ts.map (fun t => t.val i j k)).sum

theorem tot_rot (ts : List (CutSlice I F)) (i j k : I) :
    tot (ts.map rot) i j k = tot ts k i j := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [tot, val_rot] using congrArg (t.val k i j + ·) ih

theorem tot_peel {J : Type} (u : J → I) (p : I) (c : J → F) (ts : List (CutSlice I F)) (i j k : J) :
    tot (ts.map (peel u p c)) i j k =
      tot ts (u i) (u j) (u k) - c i * tot ts p (u j) (u k) := by
  induction ts with
  | nil => simp [tot]
  | cons t ts ih =>
    change (peel u p c t).val i j k + tot (ts.map _) i j k =
      (t.val _ _ _ + tot ts _ _ _) - c i * (t.val _ _ _ + tot ts _ _ _)
    rw [val_peel, ih]
    ring

def isDiag [DecidableEq I] (ts : List (CutSlice I F)) : Prop :=
  ∀ i j k, tot ts i j k = if i = j ∧ j = k then 1 else 0

theorem isDiag.rotated [DecidableEq I] {ts : List (CutSlice I F)} (h : isDiag ts) :
    isDiag (ts.map rot) := by
  intro i j k
  rw [tot_rot, h]
  have e : (k = i ∧ i = j) ↔ (i = j ∧ j = k) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> subst_vars <;> simp
  simp only [e]

theorem discardX {n : ℕ} (a : Fin (n+1) → F) (b : Fin (n+1) → Fin (n+1) → F)
    (ts : List (CutSlice (Fin (n+1)) F)) (h : isDiag (.x a b :: ts)) :
    ∃ us : List (CutSlice (Fin n) F), us.length = ts.length ∧ isDiag us := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, ∀ i, a i / a p * a p = a i := by
    by_cases hn : ∃ p, a p ≠ 0
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p, fun i => div_mul_cancel₀ _ hp⟩
    · push Not at hn
      exact ⟨0, fun i => by simp [hn]⟩
  let c := fun i => a (p.succAbove i) / a p
  refine ⟨ts.map (peel p.succAbove p c), by simp, ?_⟩
  intro i j k
  have hh := tot_peel p.succAbove p c (.x a b :: ts) i j k
  rw [h, h] at hh
  have hj : p ≠ p.succAbove j := (Fin.succAbove_ne p j).symm
  simp only [Fin.succAbove_right_inj, hj, false_and, ite_false, mul_zero, sub_zero] at hh
  change (a (p.succAbove i) - c i * a p) * b _ _ + tot (ts.map _) i j k = _ at hh
  simpa only [c, hp, sub_self, zero_mul, zero_add] using hh

theorem diagonal_lower (n : ℕ) (ts : List (CutSlice (Fin n) F)) (h : isDiag ts) :
    n ≤ ts.length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step (a : Fin (n+1) → F) (b : Fin (n+1) → Fin (n+1) → F)
        (us : List (CutSlice (Fin (n+1)) F)) (hu : isDiag (.x a b :: us)) :
        n ≤ us.length := by
      obtain ⟨vs, hv, hd⟩ := discardX a b us hu
      exact hv ▸ ih vs hd
    cases ts with
    | nil =>
      have hh := h 0 0 0
      simp [tot] at hh
    | cons t ts =>
      apply Nat.succ_le_succ
      cases t with
      | x a b => exact step a b ts h
      | y a b => simpa using step a b (ts.map rot) h.rotated
      | z a b => simpa using step a b ((ts.map rot).map rot) h.rotated.rotated

end CutSlice

inductive PairCut (I F : Type) where
  | ab (a b : I → I → F)
  | ac (a b : I → I → F)
  | ad (a b : I → I → F)

namespace PairCut
variable {I F : Type} [Field F] [Fintype I]

def val : PairCut I F → I → I → I → I → F
  | .ab a b, i,j,k,l => a i j * b k l
  | .ac a b, i,j,k,l => a i k * b j l
  | .ad a b, i,j,k,l => a i l * b j k

def contract : PairCut I F → CutSlice I F
  | .ab a b => .z (fun k => ∑ l, b k l) a
  | .ac a b => .y (fun j => ∑ l, b j l) (fun k i => a i k)
  | .ad a b => .x (fun i => ∑ l, a i l) b

theorem contract_val (t : PairCut I F) (i j k : I) :
    t.contract.val i j k = ∑ l, t.val i j k l := by
  cases t <;> simp only [contract, CutSlice.val, val, Finset.sum_mul] <;>
    apply Finset.sum_congr rfl <;> intros <;> ac_rfl

def tot (ts : List (PairCut I F)) (i j k l : I) : F :=
  (ts.map (fun t => t.val i j k l)).sum

theorem contract_tot (ts : List (PairCut I F)) (i j k : I) :
    CutSlice.tot (ts.map contract) i j k = ∑ l, tot ts i j k l := by
  induction ts with
  | nil => simp [CutSlice.tot, tot]
  | cons t ts ih =>
    change t.contract.val i j k + CutSlice.tot (ts.map _) i j k =
      ∑ l, (t.val i j k l + tot ts i j k l)
    rw [contract_val, ih, Finset.sum_add_distrib]

theorem mixed_diagonal_lower (n : ℕ) (ts : List (PairCut (Fin n) F))
    (h : ∀ i j k l, tot ts i j k l = if (i = j ∧ j = k) ∧ l = k then 1 else 0) :
    n ≤ ts.length := by
  have h3 : CutSlice.isDiag (ts.map contract) := by
    intro i j k
    rw [contract_tot]
    simp_rw [h]
    by_cases he : i = j ∧ j = k <;> simp [he]
  simpa using CutSlice.diagonal_lower n _ h3

def restrictCut {J : Type} (u v w z : J → I) : PairCut I F → PairCut J F
  | .ab a b => .ab (fun i j => a (u i) (v j)) (fun k l => b (w k) (z l))
  | .ac a b => .ac (fun i k => a (u i) (w k)) (fun j l => b (v j) (z l))
  | .ad a b => .ad (fun i l => a (u i) (z l)) (fun j k => b (v j) (w k))

theorem tot_restrict {J : Type} (u v w z : J → I) (ts : List (PairCut I F)) (i j k l : J) :
    tot (ts.map (restrictCut u v w z)) i j k l = tot ts (u i) (v j) (w k) (z l) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (restrictCut u v w z t).val i j k l + tot (ts.map _) i j k l =
      t.val _ _ _ _ + tot ts _ _ _ _
    rw [ih]
    cases t <;> rfl

abbrev Stub := Bool × Bool × Bool

def agrees (a b c d : Stub) : Prop :=
  a.1 = b.1 ∧ a.2.1 = c.1 ∧ a.2.2 = d.1 ∧
  b.2.1 = c.2.1 ∧ b.2.2 = d.2.1 ∧ c.2.2 = d.2.2

instance (a b c d : Stub) : Decidable (agrees a b c d) := by unfold agrees; infer_instance

def red (i : Fin 4) := i.val.testBit 0
def blue (i : Fin 4) := i.val.testBit 1
def v1 (i : Fin 4) : Stub := (red i, blue i, blue i)
def v2 (i : Fin 4) : Stub := (red i, red i, blue i)
def v3 (i : Fin 4) : Stub := (blue i, red i, red i)
def v4 (i : Fin 4) : Stub := (blue i, blue i, red i)

set_option maxRecDepth 8192 in
theorem path_restriction : ∀ i j k l : Fin 4,
    agrees (v1 i) (v2 j) (v3 k) (v4 l) ↔ (i = j ∧ j = k) ∧ l = k := by decide

theorem k4_mixed_lower (ts : List (PairCut Stub F))
    (h : ∀ a b c d, tot ts a b c d = if agrees a b c d then 1 else 0) :
    4 ≤ ts.length := by
  have hd := mixed_diagonal_lower 4 (ts.map (restrictCut v1 v2 v3 v4)) (by
    intro i j k l
    rw [tot_restrict, h, path_restriction])
  simpa using hd

end PairCut

#check MvPolynomial.coeff_X
#check MvPolynomial.coeff_C
#check MvPolynomial.coeff_add
#check Finset.sum_bij'
#check Finset.sum_powerset_apply_card
#check Finset.sum_pow_mul_eq_add_pow
#check Finset.prod_add
#check Finsupp.indicator_of_mem
#check Finsupp.indicator_of_notMem
#check Finset.mem_sdiff
#check Finsupp.mem_support_iff
#check Finset.card_powerset
#check Finset.sum_powerset_insert
#check Finset.powerset_insert
#check Finset.sum_image
#check Finset.sum_union
#check MvPolynomial.aeval_C
#check MvPolynomial.coeff_C_mul
#check Finsupp.single_apply



end Problem
