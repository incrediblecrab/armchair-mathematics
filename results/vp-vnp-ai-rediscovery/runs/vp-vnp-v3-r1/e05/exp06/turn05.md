```lean
namespace OctProduct

variable {I A : Type} [Fintype I] [CommSemiring A]

theorem prod_monomials (S : Finset I) (D : I → ℕ) (W : I → A) :
    (∏ i ∈ S, Polynomial.monomial (D i) (W i)) =
      Polynomial.monomial (∑ i ∈ S, D i) (∏ i ∈ S, W i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, Polynomial.monomial_mul_monomial]

def cost (D : I → ℕ) (s : I → Bool) : ℕ := ∑ i, if s i then D i else 0
def weight (W : I → A) (s : I → Bool) : A := ∏ i, if s i then W i else 1

theorem binomial_coeff (D : I → ℕ) (W : I → A) (k : ℕ) :
    (∏ i, (1 + Polynomial.monomial (D i) (W i))).coeff k =
      ∑ s : I → Bool, if cost D s = k then weight W s else 0 := by
  classical
  let item (i : I) (b : Bool) : Polynomial A :=
    Polynomial.monomial (if b then D i else 0) (if b then W i else 1)
  have he : (∏ i, (1 + Polynomial.monomial (D i) (W i))) =
      ∑ s : I → Bool, Polynomial.monomial (cost D s) (weight W s) := by
    calc
      _ = ∏ i, ∑ b : Bool, item i b := by simp [item, add_comm]
      _ = ∑ s : I → Bool, ∏ i, item i (s i) := Fintype.prod_sum _
      _ = _ := Finset.sum_congr rfl fun s _ => prod_monomials _ _ _
  rw [he]
  simp [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, eq_comm]

def pack : {d : ℕ} → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d+1, v => v 0 + 8 * pack (fun i : Fin d => v i.succ)

def radix (d : ℕ) : (Fin d → ℕ) →+ ℕ where
  toFun := pack
  map_zero' := by induction d with
                  | zero => rfl
                  | succ d ih => change 0 + 8 * pack (0 : Fin d → ℕ) = 0; simp [ih]
  map_add' := by
    intro x y
    induction d with
    | zero => rfl
    | succ d ih =>
      change x 0 + y 0 + 8 * pack ((fun i : Fin d => x i.succ) + (fun i => y i.succ)) =
        x 0 + 8 * pack (fun i : Fin d => x i.succ) + (y 0 + 8 * pack (fun i : Fin d => y i.succ))
      rw [ih]
      omega

theorem radix_inj {d : ℕ} (a b : Fin d → ℕ) (ha : ∀ i, a i < 8) (hb : ∀ i, b i < 8)
    (h : radix d a = radix d b) : a = b := by
  change pack a = pack b at h
  induction d with
  | zero => exact funext fun i => Fin.elim0 i
  | succ d ih =>
    let x := pack (fun i : Fin d => a i.succ)
    let y := pack (fun i : Fin d => b i.succ)
    change a 0 + 8*x = b 0 + 8*y at h
    have ha0 := ha 0
    have hb0 := hb 0
    have ht : x = y := by omega
    have h0 : a 0 = b 0 := by omega
    have hs := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) ht
    exact funext (Fin.cases h0 fun i => congrFun hs i)

def digits {d : ℕ} (M : I → Fin d → ℕ) (s : I → Bool) : Fin d → ℕ :=
  ∑ i, if s i then M i else 0

theorem radix_cost {d : ℕ} (M : I → Fin d → ℕ) (s : I → Bool) :
    radix d (digits M s) = cost (fun i => radix d (M i)) s := by
  unfold digits cost
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> simp

open Classical in
theorem digit_coeff {d : ℕ} (M : I → Fin d → ℕ) (W : I → A) (T : Fin d → ℕ)
    (hM : ∀ s j, digits M s j < 8) (hT : ∀ j, T j < 8) :
    (∏ i, (1 + Polynomial.monomial (radix d (M i)) (W i))).coeff (radix d T) =
      ∑ s : I → Bool, if digits M s = T then weight W s else 0 := by
  classical
  rw [binomial_coeff]
  apply Finset.sum_congr rfl
  intro s _
  rw [← radix_cost]
  have h : radix d (digits M s) = radix d T ↔ digits M s = T :=
    ⟨radix_inj _ _ (hM s) hT, congrArg (radix d)⟩
  simp only [h]

end OctProduct

#check Polynomial.coeff_mul
#check Finset.mem_antidiagonal
#check Finset.mem_antidiag
#check Finset.Nat.antidiagonal
#check Finset.Nat.mem_antidiagonal
#check Finset.sum_subtype
#check Fintype.sum_subtype
```
