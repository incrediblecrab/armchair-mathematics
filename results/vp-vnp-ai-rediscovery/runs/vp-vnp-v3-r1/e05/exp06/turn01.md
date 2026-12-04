```lean
inductive OrderedLayerTree (A : Type) where
  | leaf (gate layer : ℕ) (w : A)
  | link (gate layer : ℕ) (w : A) (child : OrderedLayerTree A)
  | fork (gate layer : ℕ) (w : A) (left right : OrderedLayerTree A)

namespace OrderedLayerTree

variable {A : Type}

def weight [Semiring A] : OrderedLayerTree A → A
  | .leaf _ _ w => w
  | .link _ _ w p => w * weight p
  | .fork _ _ w p q => w * (weight p * weight q)

def nodes : OrderedLayerTree A → ℕ
  | .leaf .. => 1
  | .link _ _ _ p => 1 + nodes p
  | .fork _ _ _ p q => 1 + nodes p + nodes q

def live : OrderedLayerTree A → ℕ → ℕ
  | .leaf _ k _, 0 => k
  | .leaf .., _ + 1 => 0
  | .link _ k _ _, 0 => k
  | .link _ _ _ p, d + 1 => live p d
  | .fork _ k _ _ _, 0 => k
  | .fork _ _ _ p q, d + 1 => live p d + live q d

inductive Valid : (t k : ℕ) → OrderedLayerTree A → Prop where
  | leaf {t k : ℕ} (w : A) (hk : 0 < k) : Valid t k (.leaf t k w)
  | link {i t k : ℕ} {p : OrderedLayerTree A} (w : A)
      (hi : i < t) (hp : Valid i k p) : Valid t k (.link t k w p)
  | fork {i j t a b : ℕ} {p q : OrderedLayerTree A} (w : A)
      (hi : i < t) (hj : j < t) (hp : Valid i a p) (hq : Valid j b q) :
      Valid t (a + b) (.fork t (a + b) w p q)

theorem Valid.pos {t k : ℕ} {p : OrderedLayerTree A} (h : Valid t k p) : 0 < k := by
  induction h <;> omega

theorem Valid.live_le {t k : ℕ} {p : OrderedLayerTree A} (h : Valid t k p) :
    ∀ d, live p d ≤ k := by
  induction h with
  | leaf w hk => intro d; cases d <;> simp [live]
  | link w hi hp ih => intro d; cases d <;> simp [live, ih]
  | fork w hi hj hp hq ihp ihq =>
    intro d
    cases d with
    | zero => exact le_rfl
    | succ d => exact Nat.add_le_add (ihp d) (ihq d)

theorem Valid.live_vanish {t k : ℕ} {p : OrderedLayerTree A} (h : Valid t k p) :
    ∀ d, t < d → live p d = 0 := by
  induction h with
  | leaf w hk => intro d hd; cases d <;> simp_all [live]
  | link w hi hp ih =>
    intro d hd
    cases d with
    | zero => omega
    | succ d => exact ih d (by omega)
  | fork w hi hj hp hq ihp ihq =>
    intro d hd
    cases d with
    | zero => omega
    | succ d => simp [live, ihp d (by omega), ihq d (by omega)]

theorem Valid.nodes_le {t k : ℕ} {p : OrderedLayerTree A} (h : Valid t k p) :
    nodes p ≤ (t + 1) * k := by
  induction h with
  | @leaf t k w hk =>
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @link i t k p w hi hp ih =>
    have h₁ := ih.trans (Nat.mul_le_mul_right k (show i + 1 ≤ t by omega))
    have h₂ := hp.pos
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    omega
  | @fork i j t a b p q w hi hj hp hq ihp ihq =>
    have h₁ := ihp.trans (Nat.mul_le_mul_right a (show i + 1 ≤ t by omega))
    have h₂ := ihq.trans (Nat.mul_le_mul_right b (show j + 1 ≤ t by omega))
    have h₃ := hp.pos
    simp only [nodes, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

end OrderedLayerTree

structure LayerExpansion (A : Type) [Semiring A] (t k : ℕ) (v : A) where
  Code : Type
  [fin : Fintype Code]
  tree : Code → OrderedLayerTree A
  valid : ∀ c, (tree c).Valid t k
  total : ∑ c, (tree c).weight = v

attribute [instance] LayerExpansion.fin
```
