```lean
namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

variable {V F : Type} {r : ℕ} [CommSemiring F]

def Op.args : Op V F r → Finset ℕ
  | .var _ | .bit _ | .lit _ => ∅
  | .add i j | .mul i j => {i,j}
  | .sq i => {i}

def Op.scope (o : Op V F r) (S : ℕ → Bits r) : Bits r :=
  match o with
  | .var _ | .lit _ => ∅
  | .bit k => {k}
  | .add i j | .mul i j => S i ∪ S j
  | .sq i => S i

def Op.read (o : Op V F r) (p : ℕ → MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ Fin r) F :=
  match o with
  | .var v => X (.inl v)
  | .bit k => X (.inr k)
  | .lit c => C c
  | .add i j => p i + p j
  | .mul i j => p i * p j
  | .sq i => p i ^ 2

def evBits (x : Bits r) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if i ∈ x then 1 else 0)

structure Plan (V F : Type) [CommSemiring F] (r m : ℕ) where
  op : ℕ → Op V F r
  pol : ℕ → MvPolynomial (V ⊕ Fin r) F
  S : ℕ → Bits r
  K : ℕ → Bits r
  before : ∀ i < m, ∀ j ∈ (op i).args, j < i
  read_ok : ∀ i < m, pol i = (op i).read pol
  scope_ok : ∀ i < m, S i = (op i).scope S
  fits : ∀ i < m, K i ⊆ S i
  pass : ∀ i < m, ∀ j ∈ (op i).args, K i ∩ S j ⊆ K j
  overlap : ∀ i < m, ∀ j k, op i = .mul j k →
    S j ∩ S k ⊆ K j ∧ S j ∩ S k ⊆ K k

theorem Op.localizes (o : Op V F r) (S : ℕ → Bits r)
    (p : ℕ → MvPolynomial (V ⊕ Fin r) F) (x : Bits r)
    (h : ∀ j ∈ o.args, ∀ z, evBits z (p j) = evBits (z ∩ S j) (p j)) :
    evBits x (o.read p) = evBits (x ∩ o.scope S) (o.read p) := by
  have sub (j : ℕ) (hj : j ∈ o.args) (hs : S j ⊆ o.scope S) :
      evBits x (p j) = evBits (x ∩ o.scope S) (p j) := by
    calc
      _ = evBits (x ∩ S j) (p j) := h j hj x
      _ = evBits ((x ∩ o.scope S) ∩ S j) (p j) := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hs]
      _ = _ := (h j hj _).symm
  cases o with
  | var v => simp [read, evBits]
  | bit k => simp [read, scope, evBits]
  | lit c => simp [read, evBits]
  | add i j =>
    simp only [read, map_add]
    exact congrArg₂ (· + ·)
      (sub i (by simp [args]) Finset.subset_union_left)
      (sub j (by simp [args]) Finset.subset_union_right)
  | mul i j =>
    simp only [read, map_mul]
    exact congrArg₂ (· * ·)
      (sub i (by simp [args]) Finset.subset_union_left)
      (sub j (by simp [args]) Finset.subset_union_right)
  | sq i =>
    simp only [read, map_pow]
    exact congrArg (· ^ 2) (sub i (by simp [args]) (fun _ hi => hi))

theorem Plan.localizes {m : ℕ} (d : Plan V F r m) (i : ℕ) :
    i < m → ∀ x, evBits x (d.pol i) = evBits (x ∩ d.S i) (d.pol i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi x
    rw [d.read_ok i hi, d.scope_ok i hi]
    apply Op.localizes
    intro j hj
    have hji := d.before i hi j hj
    exact ih j hji (hji.trans hi)

def bitFn (x : Bits r) : Fin r → Bool := fun i => decide (i ∈ x)

theorem bool_sum_powerset {R : Type} [AddCommMonoid R] (G : (Fin r → Bool) → R) :
    ∑ e : Fin r → Bool, G e = ∑ x ∈ (Finset.univ : Bits r).powerset, G (bitFn x) := by
  classical
  have inv (e : Fin r → Bool) : bitFn (Finset.univ.filter (fun i => e i = true)) = e := by
    funext j
    cases h : e j <;> simp [bitFn,h]
  apply Finset.sum_bij' (fun e _ => Finset.univ.filter fun i => e i = true) (fun x _ => bitFn x)
  · simp
  · simp
  · exact fun e _ => inv e
  · intro x _
    ext i
    simp [bitFn]
  · intro e _
    rw [inv]

theorem bool_sum_evBits (p : MvPolynomial (V ⊕ Fin r) F) :
    (∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p) =
      ∑ x ∈ (Finset.univ : Bits r).powerset, evBits x p := by
  rw [bool_sum_powerset]
  simp [evBits,bitFn]

def keys (A B I J T u : Bits r) : Finset (Bits r × Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u

theorem keys_total (A B I J T : Bits r) :
    ∑ u ∈ T.powerset, (keys A B I J T u).card ≤ 2 ^ I.card * 2 ^ J.card := by
  let D := (I.powerset ×ˢ J.powerset).filter (fun k => k.1 ∩ B = k.2 ∩ A)
  let proj := fun k : Bits r × Bits r => (k.1 ∪ k.2) ∩ T
  have hf : ∀ k ∈ D, proj k ∈ T.powerset :=
    fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right
  have he (u : Bits r) : D.filter (fun k => proj k = u) = keys A B I J T u := by
    ext k
    simp [D,proj,keys,and_assoc]
  calc
    _ = D.card := by
      simpa only [he,Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ)))
    _ ≤ (I.powerset ×ˢ J.powerset).card := Finset.card_filter_le _ _
    _ = _ := by simp

end
end Retained
```
