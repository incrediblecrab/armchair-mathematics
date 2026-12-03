```lean
noncomputable def lxMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

theorem lxMean_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℝ) :
    lxMean f = lxMean (fun x : α => lxMean (fun y : β => f (x,y))) := by
  simp only [lxMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ)]

theorem lxMean_mul {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    lxMean (fun x => f x * c) = lxMean f * c := by
  simp only [lxMean, ← Finset.sum_mul]
  ring

def lxDist (a b : Bool) : ℝ := if a = b then 0 else 1

noncomputable def lxInf {α ι : Type*} [Fintype α] [Fintype ι]
    (flip : ι → α → α) (f : α → Bool) : ℝ :=
  ∑ i, lxMean (fun x => lxDist (f x) (f (flip i x)))

def lxJoin {α β : Type*} (q : α → Option Bool) (t : β → Bool)
    (z : α × β) : Bool := (q z.1).getD (t z.2)

def lxFlip {α β ι κ : Type*} (a : ι → α → α) (b : κ → β → β) :
    ι ⊕ κ → α × β → α × β
  | .inl i, (x,y) => (a i x,y)
  | .inr j, (x,y) => (x,b j y)

def lxFair {β : Type*} [Fintype β] (t : β → Bool) : Prop :=
  ∀ F : Bool → ℝ, lxMean (fun y => F (t y)) = (F false + F true)/2

noncomputable def lxZero {α : Type*} [Fintype α] (q : α → Option Bool) : ℝ :=
  lxMean (fun x => if (q x).isNone then 1 else 0)

noncomputable def lxB {α ι : Type*} [Fintype α] [Fintype ι]
    (a : ι → α → α) (q : α → Option Bool) : ℝ :=
  ∑ i, lxMean (fun x =>
    (lxDist ((q x).getD false) ((q (a i x)).getD false) +
     lxDist ((q x).getD true) ((q (a i x)).getD true))/2)

theorem lxJoin_inf {α β ι κ : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Fintype κ] (a : ι → α → α) (b : κ → β → β)
    (q : α → Option Bool) (t : β → Bool) (hf : lxFair t) :
    lxInf (lxFlip a b) (lxJoin q t) =
      lxB a q + lxZero q * lxInf b t := by
  classical
  unfold lxInf
  rw [Fintype.sum_sum_type]
  congr 1
  · unfold lxB
    apply Finset.sum_congr rfl
    intro i _
    rw [lxMean_prod]
    congr 1
    funext x
    exact hf (fun s => lxDist ((q x).getD s) ((q (a i x)).getD s))
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [lxMean_prod]
    unfold lxZero
    rw [← lxMean_mul]
    congr 1
    funext x
    change lxMean (fun y => lxDist ((q x).getD (t y))
      ((q x).getD (t (b j y)))) = _
    cases h : q x with
    | none => simp [h]
    | some s => simp [h, lxDist, lxMean]

theorem lxFiniteCascade (I : ℕ → ℝ) (B z : ℝ) (h0 : I 0 = 1)
    (hs : ∀ k, I (k+1) = B + z * I k) (hz : z ≠ 1) (k : ℕ) :
    I k = B * (1-z^k)/(1-z) + z^k := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, pow_succ]
    field_simp
    <;> ring
```
