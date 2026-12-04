```lean
namespace PortCircuit

noncomputable def price {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (p : I → ℝ) : ℝ :=
  ∑ i, if f (flip x {i}) ≠ f x then p i else 0

theorem price_one {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : price f x (fun _ => 1) = (sensitivityAt f x : ℝ) := by
  classical
  unfold price sensitivityAt
  first
  | simpa only [Finset.sum_boole]
  | rw [← Finset.sum_filter]
    simp

private theorem price_mono {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) {p q : I → ℝ} (h : ∀ i, p i ≤ q i) :
    price f x p ≤ price f x q := by
  classical
  unfold price
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact h i | exact le_rfl

def slice {I : Type} {J : I → Type} (y : Sigma J → Bool) (i : I)
    (j : J i) : Bool := y ⟨i, j⟩

def readout {I : Type} {J : I → Type} (g : ∀ i, (J i → Bool) → Bool)
    (y : Sigma J → Bool) (i : I) : Bool := g i (slice y i)

def plug {I : Type} {J : I → Type} (f : (I → Bool) → Bool)
    (g : ∀ i, (J i → Bool) → Bool) (y : Sigma J → Bool) : Bool :=
  f (readout g y)

private theorem eq_neg {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem cross_plug {I : Type} {J : I → Type}
    (f : (I → Bool) → Bool) (g : ∀ i, (J i → Bool) → Bool)
    (y : Sigma J → Bool) (i : I) (j : J i) :
    plug f g (flip y {⟨i, j⟩}) ≠ plug f g y ↔
      f (flip (readout g y) {i}) ≠ f (readout g y) ∧
      g i (flip (slice y i) {j}) ≠ g i (slice y i) := by
  classical
  have self : slice (flip y {⟨i, j⟩}) i = flip (slice y i) {j} := by
    funext k
    by_cases h : k = j
    · subst k
      simp [slice, flip]
    · have ne : (⟨i, k⟩ : Sigma J) ≠ ⟨i, j⟩ := by
        intro e
        apply h
        simpa using e
      simp [slice, flip, h, ne]
  have at_i : readout g (flip y {⟨i, j⟩}) i = g i (flip (slice y i) {j}) :=
    congrArg (g i) self
  have off (k : I) (h : k ≠ i) :
      readout g (flip y {⟨i, j⟩}) k = readout g y k := by
    apply congrArg (g k)
    funext l
    have ne : (⟨k, l⟩ : Sigma J) ≠ ⟨i, j⟩ :=
      fun e => h (congrArg Sigma.fst e)
    simp [slice, flip, ne]
  by_cases h : g i (flip (slice y i) {j}) = g i (slice y i)
  · have e : readout g (flip y {⟨i, j⟩}) = readout g y := by
      funext k
      by_cases hk : k = i
      · subst k
        exact at_i.trans h
      · exact off k hk
    simp [plug, e, h]
  · have e : readout g (flip y {⟨i, j⟩}) = flip (readout g y) {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simpa [flip] using at_i.trans (eq_neg h)
      · simpa [flip, hk] using off k hk
    simp [plug, e, h]

theorem price_plug {I : Type} [Fintype I] {J : I → Type}
    [∀ i, Fintype (J i)] (f : (I → Bool) → Bool)
    (g : ∀ i, (J i → Bool) → Bool) (y : Sigma J → Bool) (p : Sigma J → ℝ) :
    price (plug f g) y p =
      price f (readout g y)
        (fun i => price (g i) (slice y i) (fun j => p ⟨i, j⟩)) := by
  classical
  unfold price
  first
  | rw [Fintype.sum_sigma]
  | rw [Fintype.sum_sigma']
  | rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  | rw [← Finset.univ_sigma_univ, Finset.sum_sigma']
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f (flip (readout g y) {i}) ≠ f (readout g y) <;>
    simp [cross_plug, h]

structure Realizes {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (s : Bool → ℝ) (R : Type) : Prop where
  zero : f (fun _ => false) = false
  bound : ∀ x, (sensitivityAt f x : ℝ) ≤ s (f x)
  packing : ∃ w : R → I → Bool, (∀ r, f (w r) = true) ∧
    ∀ r t i, w r i = true → w t i = true → r = t

/-- Different coordinates may use different inner gadgets and different budgets
on their two output colors. Outer witnesses may overlap: a shared coordinate
must route them to distinct packing witnesses of its own inner gadget. -/
theorem routed_substitution {I : Type} [Fintype I] {J K : I → Type}
    [∀ i, Fintype (J i)] {R : Type}
    (f : (I → Bool) → Bool) (g : ∀ i, (J i → Bool) → Bool)
    (s : ∀ _ : I, Bool → ℝ) (S : Bool → ℝ)
    (built : ∀ i, Realizes (g i) (s i) (K i))
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => s i (x i)) ≤ S (f x))
    (route : ∀ i, R → Option (K i))
    (unique_port : ∀ i r t k, route i r = some k → route i t = some k → r = t)
    (hit : ∀ r, f (fun i => (route i r).isSome) = true) :
    Realizes (plug f g) S R := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have e : readout g (fun _ => false) = fun _ => false :=
      funext fun i => (built i).zero
    simpa only [plug, e] using hz
  · intro y
    rw [← price_one, price_plug]
    refine le_trans (price_mono _ _ ?_) (budget (readout g y))
    intro i
    rw [price_one]
    exact (built i).bound _
  · choose w hw sep using fun i => (built i).packing
    let word (r : R) (v : Sigma J) : Bool :=
      match route v.1 r with
      | none => false
      | some k => w v.1 k v.2
    refine ⟨word, ?_, ?_⟩
    · intro r
      have e (i : I) : readout g (word r) i = (route i r).isSome := by
        cases hr : route i r with
        | none =>
          have l : slice (word r) i = fun _ => false := by
            funext j
            simp [slice, word, hr]
          change g i (slice (word r) i) = false
          rw [l, (built i).zero]
        | some k =>
          have l : slice (word r) i = w i k := by
            funext j
            simp [slice, word, hr]
          change g i (slice (word r) i) = true
          rw [l, hw i k]
      exact (congrArg f (funext e)).trans (hit r)
    · intro r t v hr ht
      obtain ⟨i, j⟩ := v
      cases er : route i r with
      | none => simp [word, er] at hr
      | some u =>
        cases et : route i t with
        | none => simp [word, et] at ht
        | some v =>
          have eq : u = v := sep i u v j
            (by simpa [word, er] using hr) (by simpa [word, et] using ht)
          subst v
          exact unique_port i r t u er et

end PortCircuit
```
