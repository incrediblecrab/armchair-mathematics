```lean
namespace LayerParse

inductive Tree (A : Type) : ℕ → ℕ → Type where
  | tip {t k} (hk : 0 < k) (x : A) : Tree A t k
  | unary {i t k} (hi : i < t) (side : Bool) (x : A) (p : Tree A i k) : Tree A t k
  | binary {i j t a b} (hi : i < t) (hj : j < t) (p : Tree A i a) (q : Tree A j b) :
      Tree A t (a+b)

variable {A : Type}

def nodes : {t k : ℕ} → Tree A t k → ℕ
  | _, _, .tip .. => 1
  | _, _, .unary _ _ _ p => 1 + nodes p
  | _, _, .binary _ _ p q => 1 + nodes p + nodes q

def live : {t k : ℕ} → Tree A t k → ℕ → ℕ
  | _, k, _, 0 => k
  | _, _, .tip .., _+1 => 0
  | _, _, .unary _ _ _ p, d+1 => live p d
  | _, _, .binary _ _ p q, d+1 => live p d + live q d

theorem positive {t k} (p : Tree A t k) : 0 < k := by
  induction p <;> omega

theorem node_bound {t k} (p : Tree A t k) : nodes p ≤ (t+1)*k := by
  induction p with
  | @tip t k hk x =>
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @unary i t k hi side x p ih =>
    have h₁ := ih.trans (Nat.mul_le_mul_right k hi)
    have h₂ := positive p
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @binary i j t a b hi hj p q ihp ihq =>
    have h₁ := ihp.trans (Nat.mul_le_mul_right a hi)
    have h₂ := ihq.trans (Nat.mul_le_mul_right b hj)
    have h₃ := positive p
    simp only [nodes, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

theorem live_bound {t k} (p : Tree A t k) : ∀ d, live p d ≤ k := by
  induction p with
  | tip hk x => intro d; cases d <;> simp [live]
  | unary hi side x p ih => intro d; cases d <;> simp [live, ih]
  | binary hi hj p q ihp ihq =>
    intro d
    cases d with
    | zero => exact le_rfl
    | succ d => exact Nat.add_le_add (ihp d) (ihq d)

variable [CommSemiring A]

def wt : {t k : ℕ} → Tree A t k → A
  | _, _, .tip _ x => x
  | _, _, .unary _ _ x p => x * wt p
  | _, _, .binary _ _ p q => wt p * wt q

structure Rep (A : Type) [CommSemiring A] (t k : ℕ) (v : A) where
  Code : Type
  [fin : Fintype Code]
  tree : Code → Tree A t k
  total : ∑ c, wt (tree c) = v

attribute [instance] Rep.fin

variable {i j t k a b : ℕ} {u v : A}

def empty : Rep A t k 0 where
  Code := Fin 0
  tree := Fin.elim0
  total := by simp

def singleton (hk : 0 < k) (x : A) : Rep A t k x where
  Code := Unit
  tree := fun _ => .tip hk x
  total := by simp [wt]

def join (p : Rep A t k u) (q : Rep A t k v) : Rep A t k (u+v) where
  Code := p.Code ⊕ q.Code
  tree := Sum.elim p.tree q.tree
  total := by rw [Fintype.sum_sum_type]; exact congrArg₂ (·+·) p.total q.total

def liftOne (hi : i < t) (side : Bool) (x : A) (p : Rep A i k u) :
    Rep A t k (x*u) where
  Code := p.Code
  tree := fun c => .unary hi side x (p.tree c)
  total := by simp only [wt, ← Finset.mul_sum, p.total]

def fork (hi : i < t) (hj : j < t) (p : Rep A i a u) (q : Rep A j b v) :
    Rep A t (a+b) (u*v) where
  Code := p.Code × q.Code
  tree := fun c => .binary hi hj (p.tree c.1) (q.tree c.2)
  total := by simp only [Fintype.sum_prod_type, wt, ← Finset.mul_sum, ← Finset.sum_mul,
    p.total, q.total]

def alternatives {J : Type} [Fintype J] {w : J → A} (p : ∀ z, Rep A t k (w z)) :
    Rep A t k (∑ z, w z) where
  Code := Σ z, (p z).Code
  tree := fun c => (p c.1).tree c.2
  total := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl (fun z _ => (p z).total)

inductive Gate (A : Type) (t : ℕ) where
  | input (x : A)
  | scalar (c : A)
  | add (i j : Fin t)
  | mul (i j : Fin t)

noncomputable def Gate.homogenize (L : ℕ → Polynomial A) : Gate A t → Polynomial A
  | .input x => Polynomial.monomial 1 x
  | .scalar c => Polynomial.C c
  | .add i j => L i + L j
  | .mul i j => L i * L j

theorem positive_expansion {s : ℕ} (L : ℕ → Polynomial A)
    (hL : ∀ t < s, ∃ g : Gate A t, L t = g.homogenize L) :
    ∀ t < s, ∀ k, 0 < k → Nonempty (Rep A t k ((L t).coeff k)) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht k hk
    have prev (i : Fin t) := ih i i.isLt (i.isLt.trans ht)
    obtain ⟨g,hg⟩ := hL t ht
    rw [hg]
    cases g with
    | input x =>
      by_cases h : k = 1
      · subst k
        simpa [Gate.homogenize] using
          (show Nonempty (Rep A t 1 x) from ⟨singleton (by decide) x⟩)
      · simpa [Gate.homogenize, Polynomial.coeff_monomial, h, Ne.symm h] using
          (show Nonempty (Rep A t k 0) from ⟨empty⟩)
    | scalar c =>
      simpa [Gate.homogenize, Polynomial.coeff_C, Nat.ne_of_gt hk, Ne.symm (Nat.ne_of_gt hk)] using
        (show Nonempty (Rep A t k 0) from ⟨empty⟩)
    | add i j =>
      obtain ⟨p⟩ := prev i k hk
      obtain ⟨q⟩ := prev j k hk
      simpa [Gate.homogenize] using
        (Nonempty.intro (join (liftOne i.isLt false 1 p) (liftOne j.isLt true 1 q)))
    | mul i j =>
      let S := Finset.HasAntidiagonal.antidiagonal k
      let w (d : ↥S) := (L i).coeff d.1.1 * (L j).coeff d.1.2
      have hh : ∀ d : ↥S, Nonempty (Rep A t k (w d)) := by
        rintro ⟨⟨a,b⟩,hd⟩
        have hab : a+b = k := by
          change (a,b) ∈ Finset.HasAntidiagonal.antidiagonal k at hd
          first | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hd | simpa using hd | exact?
        change Nonempty (Rep A t k ((L i).coeff a * (L j).coeff b))
        by_cases ha : a = 0
        · subst a
          rw [zero_add] at hab
          subst k
          obtain ⟨q⟩ := prev j b hk
          exact ⟨liftOne j.isLt true ((L i).coeff 0) q⟩
        by_cases hb : b = 0
        · subst b
          rw [add_zero] at hab
          subst k
          obtain ⟨p⟩ := prev i a hk
          rw [mul_comm]
          exact ⟨liftOne i.isLt false ((L j).coeff 0) p⟩
        · subst k
          obtain ⟨p⟩ := prev i a (Nat.pos_of_ne_zero ha)
          obtain ⟨q⟩ := prev j b (Nat.pos_of_ne_zero hb)
          exact ⟨fork i.isLt j.isLt p q⟩
      have all := Nonempty.intro (alternatives (fun d => Classical.choice (hh d)))
      simpa only [w, S, Gate.homogenize, Polynomial.coeff_mul, Finset.sum_coe_sort] using all

noncomputable def tagged {V R : Type} [CommSemiring R] :
    MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.monomial 1 (X v))

theorem computes_parse {V R : Type} [CommSemiring R] {p : MvPolynomial V R} {s : ℕ}
    (hp : Computes p s) :
    ∃ t < s, ∀ k, 0 < k → Nonempty (Rep (MvPolynomial V R) t k ((tagged p).coeff k)) := by
  obtain ⟨l,hl,t,ht,hout⟩ := hp
  let L (i : ℕ) := tagged (l i)
  have hL (i : ℕ) (hi : i < s) : ∃ g : Gate (MvPolynomial V R) i, L i = g.homogenize L := by
    rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,h⟩ | ⟨a,ha,b,hb,h⟩
    · exact ⟨.input (X v), by simp [L,hv,tagged,Gate.homogenize]⟩
    · exact ⟨.scalar (C c), by simp [L,hc,tagged,Gate.homogenize]⟩
    · exact ⟨.add ⟨a,ha⟩ ⟨b,hb⟩, by simp [L,h,Gate.homogenize]⟩
    · exact ⟨.mul ⟨a,ha⟩ ⟨b,hb⟩, by simp [L,h,Gate.homogenize]⟩
  refine ⟨t,ht,?_⟩
  rw [← hout]
  exact positive_expansion L hL t ht

def pick (x z : A) : Bool → Tree A 2 1
  | false => .unary (i := 0) (by decide) false 1 (.tip (by decide) x)
  | true => .unary (i := 1) (by decide) true 1 (.tip (by decide) z)

def squareTree (x z : A) (c : Bool × Bool) : Tree A 3 2 :=
  .binary (a := 1) (b := 1) (by decide) (by decide) (pick x z c.1) (pick x z c.2)

theorem mixed_count :
    (Finset.univ.filter (fun c : Bool × Bool => c.1 ≠ c.2)).card = 2 := by decide

theorem mixed_weight (x z : A) :
    (∑ c : Bool × Bool, if c.1 ≠ c.2 then wt (squareTree x z c) else 0) =
      x*z + x*z := by
  simp [Fintype.sum_prod_type, squareTree, pick, wt, mul_comm]

theorem square_weight (x z : A) :
    (∑ c : Bool × Bool, wt (squareTree x z c)) = (x+z)^2 := by
  simp [Fintype.sum_prod_type, squareTree, pick, wt]
  ring

end LayerParse

namespace OctProduct

variable {I A : Type} [CommSemiring A]

theorem prod_monomials (S : Finset I) (D : I → ℕ) (W : I → A) :
    (∏ i ∈ S, Polynomial.monomial (D i) (W i)) =
      Polynomial.monomial (∑ i ∈ S, D i) (∏ i ∈ S, W i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, Polynomial.monomial_mul_monomial]

variable [Fintype I]

def cost (D : I → ℕ) (s : I → Bool) : ℕ := ∑ i, if s i then D i else 0
def weight (W : I → A) (s : I → Bool) : A := ∏ i, if s i then W i else 1

open Classical in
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
  calc
    _ = ∑ s : I → Bool, (Polynomial.monomial (cost D s) (weight W s)).coeff k := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : cost D s = k <;>
        simp [Polynomial.coeff_monomial, Finsupp.single_apply, h, eq_comm]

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
```
