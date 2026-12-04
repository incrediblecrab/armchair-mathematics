```lean
namespace PortCircuit

noncomputable def price {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (p : I → ℝ) : ℝ :=
  ∑ i, if f (flip x {i}) ≠ f x then p i else 0

theorem price_one {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : price f x (fun _ => 1) = (sensitivityAt f x : ℝ) := by
  classical
  simp only [price, sensitivityAt, Finset.sum_boole]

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
        simpa [flip, readout] using at_i.trans (eq_neg h)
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
  rw [Fintype.sum_sigma]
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

private theorem pull_flip {I J : Type} (e : I ≃ J) (y : J → Bool) (i : I) :
    (flip y {e i}) ∘ e = flip (y ∘ e) {i} := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, Function.comp_def]
  · have h' : e k ≠ e i := fun eq => h (e.injective eq)
    simp [flip, Function.comp_def, h, h']

theorem relabel {I J R : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    {f : (I → Bool) → Bool} {s : Bool → ℝ} (h : Realizes f s R) :
    Realizes (fun y : J → Bool => f (y ∘ e)) s R := by
  classical
  refine ⟨h.zero, ?_, ?_⟩
  · intro y
    rw [← price_one]
    let a (j : J) : ℝ := if f ((flip y {j}) ∘ e) ≠ f (y ∘ e) then 1 else 0
    change (∑ j, a j) ≤ s (f (y ∘ e))
    calc
      (∑ j, a j) = ∑ i, a (e i) := (e.sum_comp a).symm
      _ = price f (y ∘ e) (fun _ => 1) := by simp only [a, price, pull_flip]
      _ ≤ _ := by rw [price_one]; exact h.bound _
  · obtain ⟨w, hw, sep⟩ := h.packing
    refine ⟨fun r j => w r (e.symm j), ?_, ?_⟩
    · intro r
      simpa [Function.comp_def] using hw r
    · intro r t j
      exact sep r t (e.symm j)

theorem card_le_blocks {I R : Type} [Fintype I] [Fintype R]
    {f : (I → Bool) → Bool} {s : Bool → ℝ} (h : Realizes f s R) :
    Fintype.card R ≤ blockSensitivity f := by
  classical
  obtain ⟨w, hw, sep⟩ := h.packing
  let z : I → Bool := fun _ => false
  let B (r : R) := Finset.univ.filter fun i => w r i = true
  have memB (r : R) (i : I) : i ∈ B r ↔ w r i = true := by simp [B]
  have fb (r : R) : flip z (B r) = w r := by
    funext i
    cases hi : w r i <;> simp [flip, z, B, hi]
  have hit (r : R) : f (flip z (B r)) ≠ f z := by
    simp [fb, hw, z, h.zero]
  have hn (r : R) : (B r).Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    simpa [he, flip] using hit r
  have inj : Function.Injective B := by
    intro r t eq
    obtain ⟨i, hi⟩ := hn r
    exact sep r t i ((memB r i).mp hi) ((memB t i).mp (eq ▸ hi))
  let blocks := Finset.univ.image B
  have cb : blocks.card = Fintype.card R := by
    simp [blocks, Finset.card_image_of_injective _ inj]
  have ok : (∀ A ∈ blocks, ∀ D ∈ blocks, A ≠ D → Disjoint A D) ∧
      (∀ A ∈ blocks, A.Nonempty ∧ f (flip z A) ≠ f z) := by
    constructor
    · intro A hA D hD ne
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hD
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact ne (congrArg B (sep r t i ((memB r i).mp hi) ((memB t i).mp hj)))
    · intro A hA
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hn r, hit r⟩
  calc
    Fintype.card R = blocks.card := cb.symm
    _ ≤ blockSensitivityAt f z := by
      unfold blockSensitivityAt
      apply Finset.le_sup_of_le (Finset.mem_univ blocks)
      simp only [if_pos ok, le_refl]
    _ ≤ blockSensitivity f :=
      Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ z)

theorem bound_of_P (hP : P) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I R : Type) [Fintype I] [Fintype R] (f : (I → Bool) → Bool) (n : ℕ),
      Realizes f (fun _ => (n : ℝ)) R → (Fintype.card R : ℝ) ≤ C * (n : ℝ)^2 := by
  classical
  obtain ⟨C, hC⟩ := hP
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro I R _ _ f n h
  let e := Fintype.equivFin I
  let g (x : Fin (Fintype.card I) → Bool) := f (x ∘ e)
  have hg : Realizes g (fun _ => (n : ℝ)) R := relabel e h
  have hs : sensitivity g ≤ n := by
    unfold sensitivity
    apply Finset.sup_le
    intro x _
    exact_mod_cast hg.bound x
  calc
    (Fintype.card R : ℝ) ≤ (blockSensitivity g : ℝ) := by
      exact_mod_cast card_le_blocks hg
    _ ≤ C * (sensitivity g : ℝ)^2 := hC _ g
    _ ≤ max C 0 * (sensitivity g : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * (n : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _

end PortCircuit
```
