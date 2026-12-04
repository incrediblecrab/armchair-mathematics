```lean
namespace LayerParse

inductive Tree (A : Type) : ℕ → ℕ → Type where
  | tip {t k} (hk : 0 < k) (x : A) : Tree A t k
  | unary {i t k} (hi : i < t) (side : Bool) (x : A) (p : Tree A i k) : Tree A t k
  | binary {i j t a b} (hi : i < t) (hj : j < t) (p : Tree A i a) (q : Tree A j b) :
      Tree A t (a+b)

variable {A : Type} [CommSemiring A]

def wt : {t k : ℕ} → Tree A t k → A
  | _, _, .tip _ x => x
  | _, _, .unary _ _ x p => x * wt p
  | _, _, .binary _ _ p q => wt p * wt q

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

theorem positive_expansion (G : ∀ t, Gate A t) (L : ℕ → Polynomial A)
    (hL : ∀ t, L t = (G t).homogenize L) :
    ∀ t k, 0 < k → Nonempty (Rep A t k ((L t).coeff k)) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro k hk
    rw [hL t]
    cases G t with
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
      obtain ⟨p⟩ := ih i i.isLt k hk
      obtain ⟨q⟩ := ih j j.isLt k hk
      simpa [Gate.homogenize] using
        (Nonempty.intro (join (liftOne i.isLt false 1 p) (liftOne j.isLt true 1 q)))
    | mul i j =>
      let S := Finset.antidiagonal k
      let w (d : ↥S) := (L i).coeff d.1.1 * (L j).coeff d.1.2
      have hh : ∀ d : ↥S, Nonempty (Rep A t k (w d)) := by
        rintro ⟨⟨a,b⟩,hd⟩
        have hab : a+b = k := Finset.mem_antidiagonal.mp hd
        change Nonempty (Rep A t k ((L i).coeff a * (L j).coeff b))
        by_cases ha : a = 0
        · subst a
          rw [zero_add] at hab
          subst k
          obtain ⟨q⟩ := ih j j.isLt b hk
          exact ⟨liftOne j.isLt true ((L i).coeff 0) q⟩
        by_cases hb : b = 0
        · subst b
          rw [add_zero] at hab
          subst k
          obtain ⟨p⟩ := ih i i.isLt a hk
          rw [mul_comm]
          exact ⟨liftOne i.isLt false ((L j).coeff 0) p⟩
        · subst k
          obtain ⟨p⟩ := ih i i.isLt a (Nat.pos_of_ne_zero ha)
          obtain ⟨q⟩ := ih j j.isLt b (Nat.pos_of_ne_zero hb)
          exact ⟨fork i.isLt j.isLt p q⟩
      have all := Nonempty.intro (alternatives (fun d => Classical.choice (hh d)))
      simpa [w, S, Gate.homogenize, Polynomial.coeff_mul, Finset.sum_coe_sort] using all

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
  simp [Fintype.sum_prod_type, Fintype.sum_bool, squareTree, pick, wt, mul_comm]

theorem square_weight (x z : A) :
    (∑ c : Bool × Bool, wt (squareTree x z c)) = (x+z)^2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, squareTree, pick, wt]
  ring

end LayerParse
```
