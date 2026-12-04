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

def Gate.homogenize (L : ℕ → Polynomial A) : Gate A t → Polynomial A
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
  | h t ih =>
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

end LayerParse

#check Fintype.prod_sum
#check Finset.prod_add
#check Polynomial.coeff_prod
#check Polynomial.monomial_mul_monomial
#check Polynomial.coeff_sum
#check Finset.sum_coe_sort
#check Fintype.sum_sigma
```
