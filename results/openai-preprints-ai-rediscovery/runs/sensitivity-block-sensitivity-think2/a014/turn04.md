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

private theorem price_scale {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (a : ℝ) (p : I → ℝ) :
    price f x (fun i => a * p i) = a * price f x p := by
  classical
  unfold price
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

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
    simp [flip]
  · have h' : e k ≠ e i := fun eq => h (e.injective eq)
    simp [flip, h, h']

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
    have ez : flip z (B r) = z := by
      rw [he]
      funext i
      simp [flip]
    exact hit r (congrArg f ez)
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

private theorem transport {I R Q : Type} [Fintype I] {f : (I → Bool) → Bool}
    {s t : Bool → ℝ} (h : Realizes f s R) (e : Q ≃ R) (ht : ∀ c, s c ≤ t c) :
    Realizes f t Q := by
  obtain ⟨w, hw, sep⟩ := h.packing
  exact ⟨h.zero, fun x => (h.bound x).trans (ht _),
    fun q => w (e q), fun q => hw (e q),
    fun a b i ha hb => e.injective (sep _ _ i ha hb)⟩

structure Circuit where
  Pins : Type
  fin : Fintype Pins
  run : (Pins → Bool) → Bool

attribute [local instance] Circuit.fin

def Can (Q : Type) (s : Bool → ℝ) : Prop :=
  ∃ D : Circuit, Realizes D.run s Q

private noncomputable def twin {A : Type} (x : A × Bool → Bool) : Bool :=
  decide ((∀ a, x (a,false) = x (a,true)) ∧ ∃ a, x (a,false) = true)

private theorem twin_true {A : Type} (x : A × Bool → Bool) :
    twin x = true ↔ (∀ a, x (a,false) = x (a,true)) ∧ ∃ a, x (a,false) = true := by
  classical
  simp [twin]

private theorem twins (A : Type) [Fintype A] :
    Realizes (@twin A) (fun c => if c then 2 * (Fintype.card A : ℝ) else 2) A := by
  classical
  refine ⟨by simp [twin], ?_, ?_⟩
  · intro x
    cases he : twin x with
    | true =>
      have h : sensitivityAt twin x ≤ Fintype.card (A × Bool) := Finset.card_le_univ _
      have h' : sensitivityAt twin x ≤ 2 * Fintype.card A := by
        simpa [Fintype.card_prod, Nat.mul_comm] using h
      change (sensitivityAt twin x : ℝ) ≤ 2 * (Fintype.card A : ℝ)
      exact_mod_cast h'
    | false =>
      let U := Finset.univ.filter fun i : A × Bool => twin (flip x {i}) ≠ twin x
      have agree (i : A × Bool) (hi : i ∈ U) :
          ∀ a, flip x {i} (a,false) = flip x {i} (a,true) := by
        have hc : twin (flip x {i}) ≠ twin x := (Finset.mem_filter.mp hi).2
        apply ((twin_true _).mp (show twin (flip x {i}) = true by
          simpa only [he, Bool.not_false] using eq_neg hc)).1
      have hsize : U.card ≤ 2 := by
        by_cases same : ∀ a, x (a,false) = x (a,true)
        · have sub : U ⊆ (∅ : Finset (A × Bool)) := by
            rintro ⟨a,b⟩ hi
            have hh := agree (a,b) hi a
            cases b <;> cases hv : x (a,true) <;> simp [flip, same a, hv] at hh
          exact (Finset.card_le_card sub).trans (by simp)
        · push_neg at same
          obtain ⟨a,ha⟩ := same
          have sub : U ⊆ {(a,false),(a,true)} := by
            rintro ⟨b,t⟩ hi
            by_cases hab : a = b
            · subst b
              cases t <;> simp
            · have hh := agree (b,t) hi a
              exact (ha (by simpa [flip, hab] using hh)).elim
          exact (Finset.card_le_card sub).trans (by simp)
      change (U.card : ℝ) ≤ 2
      exact_mod_cast hsize
  · refine ⟨fun a v => decide (v.1 = a), ?_, ?_⟩
    · intro a
      apply (twin_true _).mpr
      exact ⟨fun _ => rfl, a, by simp⟩
    · intro a b v ha hb
      exact (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)

private noncomputable def anyBit {A : Type} (x : A → Bool) : Bool :=
  decide (∃ a, x a = true)

private theorem anyBit_true {A : Type} (x : A → Bool) :
    anyBit x = true ↔ ∃ a, x a = true := by
  classical
  simp [anyBit]

theorem square_grid (A : Type) [Fintype A] :
    Can (A × A) (fun _ => 2 * (Fintype.card A : ℝ)) := by
  classical
  let g := fun _ : A => @twin A
  refine ⟨⟨Σ _ : A, A × Bool, inferInstance, plug (@anyBit A) g⟩, ?_⟩
  refine routed_substitution (@anyBit A) g
    (fun _ c => if c then 2 * (Fintype.card A : ℝ) else 2)
    (fun _ => 2 * (Fintype.card A : ℝ)) (fun _ => twins A)
    (by simp [anyBit]) ?_
    (fun i (r : A × A) => if r.1 = i then some r.2 else none) ?_ ?_
  · intro x
    by_cases h : ∃ a, x a = true
    · obtain ⟨a,ha⟩ := h
      have off (i : A) (hi : i ≠ a) : anyBit (flip x {i}) = anyBit x := by
        have h₁ : ∃ j, flip x {i} j = true := ⟨a, by simp [flip, Ne.symm hi, ha]⟩
        simp [anyBit, h₁, show ∃ j, x j = true from ⟨a, ha⟩]
      unfold price
      calc
        _ ≤ ∑ i : A, (if i = a then 2 * (Fintype.card A : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            by_cases hc : anyBit (flip x {a}) ≠ anyBit x <;> simp [hc, ha] <;> positivity
          · simp [hi, off i hi]
        _ = _ := by simp
    · have hx (i : A) : x i = false := by
        cases e : x i with
        | false => rfl
        | true => exact (h ⟨i,e⟩).elim
      unfold price
      calc
        _ ≤ ∑ _i : A, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hc : anyBit (flip x {i}) ≠ anyBit x <;> simp [hc, hx]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
  · rintro i ⟨a,b⟩ ⟨c,d⟩ k hr ht
    by_cases h₁ : a = i <;> by_cases h₂ : c = i <;> simp_all
  · rintro ⟨a,b⟩
    apply (anyBit_true _).mpr
    exact ⟨a, by simp⟩

theorem square_port_seed_notP {I R : Type} [Fintype I] [Fintype R]
    (f : (I → Bool) → Bool) (T : I → Type) [∀ i, Fintype (T i)]
    (k : ℕ) (hk : 0 < k) (v : Bool → ℕ) (hv : ∀ c, 1 ≤ v c)
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => (Fintype.card (T i) : ℝ) * (v (x i) : ℝ))
      ≤ (k : ℝ) * (v (f x) : ℝ))
    (route : ∀ i, R → Option (T i × T i))
    (unique_port : ∀ i r t p, route i r = some p → route i t = some p → r = t)
    (hit : ∀ r, f (fun i => (route i r).isSome) = true)
    (gain : k^2 < Fintype.card R) : ¬ P := by
  classical
  let m := Fintype.card R
  have build (n : ℕ) : ∀ (A : Type) [Fintype A],
      Can (Fin (m^n * Fintype.card A ^ 2))
        (fun c => 2 * (Fintype.card A : ℝ) * (k : ℝ)^n * (v c : ℝ)) := by
    induction n with
    | zero =>
      intro A _
      obtain ⟨D,h⟩ := square_grid A
      let e : Fin (m^0 * Fintype.card A ^ 2) ≃ A × A :=
        Fintype.equivOfCardEq (by simp [pow_two])
      refine ⟨D, transport h e ?_⟩
      intro c
      simp only [pow_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hv c)
    | succ n ih =>
      intro A _
      let D := Fin (m^n * Fintype.card A ^ 2)
      choose H hH using fun i : I => ih (A × T i)
      let a : ℝ := 2 * (Fintype.card A : ℝ) * (k : ℝ)^n
      have built (i : I) :
          Realizes (H i).run (fun c => a * ((Fintype.card (T i) : ℝ) * (v c : ℝ)))
            (D × (T i × T i)) := by
        let e : (D × (T i × T i)) ≃ Fin (m^n * Fintype.card (A × T i)^2) :=
          Fintype.equivOfCardEq (by simp [D, Fintype.card_prod, pow_two] <;> ring)
        apply transport (hH i) e
        intro c
        apply le_of_eq
        simp [a, Fintype.card_prod] <;> ring
      have lifted : Realizes (plug f (fun i => (H i).run))
          (fun c => 2 * (Fintype.card A : ℝ) * (k : ℝ)^(n+1) * (v c : ℝ))
          (D × R) := by
        refine routed_substitution f (fun i => (H i).run) _ _ built hz ?_
          (fun i q => (route i q.2).map fun z => (q.1,z)) ?_ ?_
        · intro x
          rw [price_scale]
          calc
            _ ≤ a * ((k : ℝ) * (v (f x) : ℝ)) :=
              mul_le_mul_of_nonneg_left (budget x) (by dsimp [a]; positivity)
            _ = _ := by dsimp [a]; rw [pow_succ]; ring
        · rintro i ⟨d,r⟩ ⟨e,t⟩ ⟨u,z⟩ hr ht
          cases h₁ : route i r with
          | none => simp [h₁] at hr
          | some l =>
            cases h₂ : route i t with
            | none => simp [h₂] at ht
            | some j =>
              have p : d = u ∧ l = z := by simpa [h₁] using hr
              have q : e = u ∧ j = z := by simpa [h₂] using ht
              exact Prod.ext (p.1.trans q.1.symm)
                (unique_port i r t z (h₁.trans (congrArg some p.2))
                  (h₂.trans (congrArg some q.2)))
        · rintro ⟨d,r⟩
          have e (i : I) :
              ((route i r).map (fun z => (d,z))).isSome = (route i r).isSome := by
            cases route i r <;> rfl
          exact (congrArg f (funext e)).trans (hit r)
      let e : Fin (m^(n+1) * Fintype.card A ^ 2) ≃ D × R :=
        Fintype.equivOfCardEq (by simp [D, m, pow_succ] <;> ring)
      exact ⟨⟨Σ i, (H i).Pins, inferInstance, plug f (fun i => (H i).run)⟩,
        transport lifted e (fun _ => le_rfl)⟩
  intro hP
  obtain ⟨C, _, hC⟩ := bound_of_P hP
  let V := max (v false) (v true)
  have vv (c : Bool) : v c ≤ V := by
    cases c
    · exact le_max_left _ _
    · exact le_max_right _ _
  have each (n : ℕ) :
      (m : ℝ)^n ≤ C * (2 * (k : ℝ)^n * (V : ℝ))^2 := by
    obtain ⟨G,hG⟩ := build n Unit
    let N := 2 * k^n * V
    have hh : Realizes G.run (fun _ => (N : ℝ)) (Fin (m^n * Fintype.card Unit ^ 2)) := by
      apply transport hG (Equiv.refl _)
      intro c
      simp only [N, Fintype.card_unit, Nat.cast_one, mul_one, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast vv c) (by positivity)
    simpa [N] using hC G.Pins (Fin (m^n * Fintype.card Unit ^ 2)) G.run N hh
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let q := (m : ℝ) / (k : ℝ)^2
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by positivity : 0 < (k : ℝ)^2)).2
    rw [one_mul]
    exact_mod_cast gain
  have bounded (n : ℕ) : q^n ≤ C * (2 * (V : ℝ))^2 := by
    dsimp [q]
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).2
    have ep : ((k : ℝ)^2)^n = ((k : ℝ)^n)^2 := by
      rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
    calc
      _ ≤ _ := each n
      _ = _ := by rw [ep]; ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((C * (2 * (V : ℝ))^2) / (q - 1))
  have hl := (div_lt_iff₀ (by linarith : 0 < q - 1)).1 hn
  have lower (j : ℕ) : 1 + (j : ℝ) * (q - 1) ≤ q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ q by linarith)
      have hnn : 0 ≤ (j : ℝ) * (q - 1)^2 := by positivity
      nlinarith only [h, hnn]
  linarith only [bounded n, lower n, hl]

/-- A seed can be specified by a table, integer prices, and a multiset of
accepting words. Only the occurrence count at each coordinate matters. -/
theorem square_load_seed_notP {I R : Type} [Fintype I] [Fintype R]
    (f : (I → Bool) → Bool) (p : I → ℕ) (k : ℕ) (hk : 0 < k)
    (v : Bool → ℕ) (hv : ∀ c, 1 ≤ v c)
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => (p i : ℝ) * (v (x i) : ℝ))
      ≤ (k : ℝ) * (v (f x) : ℝ))
    (w : R → I → Bool) (hit : ∀ r, f (w r) = true)
    (load : ∀ i, Fintype.card {r : R // w r i = true} ≤ (p i)^2)
    (gain : k^2 < Fintype.card R) : ¬ P := by
  classical
  let idx (i : I) := Fintype.equivFin {r : R // w r i = true}
  let enc (i : I) (r : {r : R // w r i = true}) : Fin ((p i)^2) :=
    ⟨(idx i r).val, lt_of_lt_of_le (idx i r).isLt (load i)⟩
  let slots (i : I) : Fin ((p i)^2) ≃ Fin (p i) × Fin (p i) :=
    Fintype.equivOfCardEq (by simp [pow_two])
  let pack (i : I) (r : {r : R // w r i = true}) := slots i (enc i r)
  have pinj (i : I) : Function.Injective (pack i) := by
    intro a b h
    have e : enc i a = enc i b := (slots i).injective h
    apply (idx i).injective
    apply Fin.ext
    exact congrArg Fin.val e
  let route (i : I) (r : R) : Option (Fin (p i) × Fin (p i)) :=
    if h : w r i = true then some (pack i ⟨r,h⟩) else none
  apply square_port_seed_notP f (fun i => Fin (p i)) k hk v hv hz ?_ route ?_ ?_ gain
  · intro x
    simpa only [Fintype.card_fin] using budget x
  · intro i r t u hr ht
    by_cases h₁ : w r i = true
    · by_cases h₂ : w t i = true
      · have eq : some (pack i ⟨r,h₁⟩) = some (pack i ⟨t,h₂⟩) := by
          simpa only [route, dif_pos h₁, dif_pos h₂] using hr.trans ht.symm
        exact congrArg Subtype.val (pinj i (Option.some.inj eq))
      · rw [show route i t = none from dif_neg h₂] at ht
        cases ht
    · rw [show route i r = none from dif_neg h₁] at hr
      cases hr
  · intro r
    have e : (fun i => (route i r).isSome) = w r := by
      funext i
      by_cases h : w r i = true
      · rw [show route i r = some (pack i ⟨r,h⟩) from dif_pos h]
        exact h.symm
      · rw [show route i r = none from dif_neg h]
        cases hb : w r i with
        | false => rfl
        | true => exact (h hb).elim
    exact (congrArg f e).trans (hit r)

end PortCircuit
```
