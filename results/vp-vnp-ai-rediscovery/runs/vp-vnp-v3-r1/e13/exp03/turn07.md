```lean
namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)
def cell {r : ℕ} (S K t : Bits r) := S.powerset.filter (fun x => x ∩ K = t)
def marginal {r : ℕ} {R : Type} [AddCommMonoid R] (S K t : Bits r) (f : Bits r → R) : R :=
  ∑ x ∈ cell S K t, f x
def keys {r : ℕ} (A B I J T u : Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

variable {V F : Type} [CommSemiring F] {r m : ℕ}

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

def Op.cost (o : Op V F r) (S K : ℕ → Bits r) (T u : Bits r) (b : ℕ) :=
  match o with
  | .mul i j => 1 + (keys (S i) (S j) (K i) (K j) T u).card * 2
  | _ => 2 * b + 7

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

theorem Plan.localizes (d : Plan V F r m) (i : ℕ) :
    i < m → ∀ x, evBits x (d.pol i) = evBits (x ∩ d.S i) (d.pol i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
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
      simpa [he] using (Finset.sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ)))
    _ ≤ (I.powerset ×ˢ J.powerset).card := Finset.card_filter_le _ _
    _ = _ := by simp

theorem Op.row_budget (o : Op V F r) (S K : ℕ → Bits r) (T : Bits r) (b : ℕ)
    (hT : 2^T.card ≤ b) (hK : ∀ j ∈ o.args, 2^(K j).card ≤ b) :
    ∑ u ∈ T.powerset, o.cost S K T u b ≤ b * (2*b+7) := by
  by_cases h : ∃ i j, o = .mul i j
  · obtain ⟨i,j,rfl⟩ := h
    let N := fun u => (keys (S i) (S j) (K i) (K j) T u).card
    have hc : ∑ u ∈ T.powerset, N u ≤ b*b :=
      (keys_total _ _ _ _ _).trans (Nat.mul_le_mul
        (hK i (by simp [args])) (hK j (by simp [args])))
    calc
      _ = 2^T.card + (∑ u ∈ T.powerset, N u) * 2 := by
        simp [cost,N,Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ b + (b*b)*2 := Nat.add_le_add hT (Nat.mul_le_mul_right 2 hc)
      _ ≤ _ := by nlinarith
  · have he (u : Bits r) : o.cost S K T u b = 2*b+7 := by
      cases o <;> simp_all [cost]
    simpa [he] using (Nat.mul_le_mul_right (2*b+7) hT)

-- Test the assembly against the interfaces from turns 4 and 6.
inductive Atom (B : Set (MvPolynomial V F)) : MvPolynomial V F → Prop
  | var (v : V) : Atom B (X v)
  | lit (c : F) : Atom B (C c)
  | add {x y} : x ∈ B → y ∈ B → Atom B (x + y)
  | mul {x y} : x ∈ B → y ∈ B → Atom B (x * y)
def combine (mul : Bool) (x y : MvPolynomial V F) := if mul then x * y else x + y
inductive Recipe (B : Set (MvPolynomial V F)) : MvPolynomial V F → ℕ → Prop
  | old {p} : p ∈ B → Recipe B p 0
  | fresh {p} : Atom ∅ p → Recipe B p 1
  | bin (op : Bool) {x y a b} : Recipe B x a → Recipe B y b →
      Recipe B (combine op x y) (a + b + 1)
  | square {x a} : Recipe B x a → Recipe B (x ^ 2) (a + 1)
  | budget {p a b} : Recipe B p a → a ≤ b → Recipe B p b

def stored {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (n : ℕ) : Set (MvPolynomial V F) :=
  {p | ∃ i < n, ∃ a ∈ row i, val i a = p}

theorem staged_output {α : Type} (row : ℕ → Finset α) (val : ℕ → α → MvPolynomial V F)
    (cost : ℕ → α → ℕ) {m L : ℕ}
    (hr : ∀ i < m, ∀ a ∈ row i, Recipe (stored row val i) (val i a) (cost i a))
    (hb : ∀ i < m, ∑ a ∈ row i, cost i a ≤ L)
    {i a} (hi : i < m) (ha : a ∈ row i) : Computes (val i a) (m * L) := by sorry

theorem recipe_extend {B : Set (MvPolynomial V F)} {S A T I u : Bits r}
    (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (pass : T ∩ A ⊆ I)
    (f : Bits r → MvPolynomial V F)
    (hold : ∀ a ∈ I.powerset, marginal A I a f ∈ B) {b : ℕ} (hI : 2^I.card ≤ b) :
    Recipe B (marginal S T u (fun x => f (x ∩ A))) (1 + b + 2) := by sorry

theorem gate_recipe [CharP F 2] (o : Op V F r) (S K : ℕ → Bits r)
    (p : ℕ → MvPolynomial (V ⊕ Fin r) F) (B : Set (MvPolynomial V F))
    (T u : Bits r) (b : ℕ) (huT : u ⊆ T) (hTS : T ⊆ o.scope S)
    (hlocal : ∀ j ∈ o.args, ∀ x, evBits x (p j) = evBits (x ∩ S j) (p j))
    (hold : ∀ j ∈ o.args, ∀ a ∈ (K j).powerset,
      marginal (S j) (K j) a (fun x => evBits x (p j)) ∈ B)
    (hfit : ∀ j ∈ o.args, K j ⊆ S j)
    (hpass : ∀ j ∈ o.args, T ∩ S j ⊆ K j)
    (hwidth : ∀ j ∈ o.args, 2^(K j).card ≤ b)
    (hover : ∀ i j, o = .mul i j → S i ∩ S j ⊆ K i ∧ S i ∩ S j ⊆ K j) :
    Recipe B (marginal (o.scope S) T u (fun x => evBits x (o.read p))) (o.cost S K T u b) := by
  sorry

def Plan.table (d : Plan V F r m) (i : ℕ) (u : Bits r) :=
  marginal (d.S i) (d.K i) u (fun x => evBits x (d.pol i))

theorem Plan.extract [CharP F 2] (d : Plan V F r m) (out : ℕ) (hout : out < m)
    (b : ℕ) (width : ∀ i < m, 2^(d.K i).card ≤ b) :
    Computes (∑ e : Fin r → Bool,
      aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) (d.pol out))
      ((m+1) * (b*(2*b+7))) := by
  let target := ∑ e : Fin r → Bool,
    aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) (d.pol out)
  let row := fun n : ℕ => if n < m then (d.K n).powerset else ({∅} : Finset (Bits r))
  let val := fun n u => if n < m then d.table n u else target
  let cost := fun n u => if n < m then (d.op n).cost d.S d.K (d.K n) u b else 1+b+2
  have avail {i n : ℕ} (hi : i < m) (hin : i < n) (u : Bits r) (hu : u ∈ (d.K i).powerset) :
      d.table i u ∈ stored row val n :=
    ⟨i,hin,u,by simpa [row,hi] using hu,by simp [val,hi]⟩
  have finalRow (n : ℕ) (hn : m ≤ n) : Recipe (stored row val n) target (1+b+2) := by
    have he : target = marginal Finset.univ ∅ ∅
        (fun x => evBits (x ∩ d.S out) (d.pol out)) := by
      dsimp only [target]
      rw [bool_sum_evBits]
      simp only [marginal, cell, Finset.inter_empty, Finset.filter_true_of_mem
        (fun _ _ => (rfl : (∅ : Bits r) = ∅))]
      exact Finset.sum_congr rfl fun x _ => d.localizes out hout x
    rw [he]
    exact recipe_extend (Finset.subset_univ _) (Finset.empty_subset _) (Finset.empty_subset _)
      (by simp) _ (avail hout (hout.trans_le hn)) (width out hout)
  have hr : ∀ n < m+1, ∀ u ∈ row n, Recipe (stored row val n) (val n u) (cost n u) := by
    intro n _ u hu
    by_cases hn : n < m
    · have prev (j : ℕ) (hj : j ∈ (d.op n).args) : j < m := (d.before n hn j hj).trans hn
      have h := gate_recipe (d.op n) d.S d.K d.pol (stored row val n) (d.K n) u b
        (Finset.mem_powerset.mp (by simpa [row,hn] using hu))
        (by rw [← d.scope_ok n hn]; exact d.fits n hn)
        (fun j hj => d.localizes j (prev j hj))
        (fun j hj => avail (prev j hj) (d.before n hn j hj))
        (fun j hj => d.fits j (prev j hj)) (d.pass n hn)
        (fun j hj => width j (prev j hj)) (d.overlap n hn)
      simpa only [val,cost,if_pos hn,Plan.table,←d.scope_ok n hn,←d.read_ok n hn] using h
    · simpa only [val,cost,if_neg hn] using finalRow n (Nat.le_of_not_lt hn)
  have hb : ∀ n < m+1, ∑ u ∈ row n, cost n u ≤ b*(2*b+7) := by
    intro n _
    by_cases hn : n < m
    · simpa only [row,cost,if_pos hn] using
        (d.op n).row_budget d.S d.K (d.K n) b (width n hn)
          (fun j hj => width j ((d.before n hn j hj).trans hn))
    · have hpos : 1 ≤ b := (show 0 < 2^(d.K out).card by positivity).trans_le (width out hout)
      simp [row,cost,hn]
      nlinarith
  have result := staged_output row val cost hr hb (i := m) (a := ∅)
    (Nat.lt_succ_self _) (by simp [row])
  simpa [val,target] using result

end
end Retained
```
