```lean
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
```
