```lean
noncomputable def fhPick {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) : T :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_spec {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) :
    fhPick A hA π ∈ A ∧ ∀ x ∈ A, π (fhPick A hA π) ≤ π x :=
  Classical.choose_spec (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_unique {T B : Type*} [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B) {a : T}
    (ha : a ∈ A) (hl : ∀ x ∈ A, π a ≤ π x) :
    fhPick A hA π = a := by
  obtain ⟨hm, hmin⟩ := fhPick_spec A hA π
  exact π.injective (le_antisymm (hmin a ha) (hl _ hm))

private def fhPrecomp {T B : Type*} (e : T ≃ T) : (T ≃ B) ≃ (T ≃ B) where
  toFun π := e.trans π
  invFun π := e.symm.trans π
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

private theorem fhSwap_iff {T B : Type*} [DecidableEq T] [LinearOrder B]
    (A : Finset T) (hA : A.Nonempty) (π : T ≃ B)
    (a b : T) (ha : a ∈ A) (hb : b ∈ A) :
    fhPick A hA ((Equiv.swap a b).trans π) = a ↔ fhPick A hA π = b := by
  have keep (x : T) (hx : x ∈ A) : Equiv.swap a b x ∈ A := by
    by_cases h₁ : x = a
    · simpa [h₁] using hb
    by_cases h₂ : x = b
    · simpa [h₂] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have cancel (x : T) : Equiv.swap a b (Equiv.swap a b x) = x :=
    (Equiv.swap a b).left_inv x
  constructor
  · intro h
    apply fhPick_unique A hA π hb
    intro x hx
    have H := (fhPick_spec A hA ((Equiv.swap a b).trans π)).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, cancel] using H
  · intro h
    apply fhPick_unique A hA ((Equiv.swap a b).trans π) ha
    intro x hx
    have H := (fhPick_spec A hA π).2 _ (keep x hx)
    rw [h] at H
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using H

private theorem fhFirst_weighted {T B : Type*} [Fintype T] [DecidableEq T]
    [Fintype B] [LinearOrder B] (A : Finset T) (hA : A.Nonempty) (w : T → ℝ) :
    (A.card : ℝ) * (∑ π : T ≃ B, w (fhPick A hA π)) =
      (Fintype.card (T ≃ B) : ℝ) * ∑ b ∈ A, w b := by
  classical
  let N (z : T) := ∑ π : T ≃ B, if fhPick A hA π = z then (1 : ℝ) else 0
  have eqN (a b : T) (ha : a ∈ A) (hb : b ∈ A) : N a = N b := by
    let F (π : T ≃ B) := if fhPick A hA π = a then (1 : ℝ) else 0
    calc
      N a = ∑ π : T ≃ B, F ((Equiv.swap a b).trans π) :=
        ((fhPrecomp (B := B) (Equiv.swap a b)).sum_comp F).symm
      _ = N b := by
        apply Finset.sum_congr rfl
        intro π _
        simp only [F, fhSwap_iff A hA π a b ha hb]
  have hN (a : T) (ha : a ∈ A) : (A.card : ℝ) * N a = Fintype.card (T ≃ B) := by
    calc
      _ = ∑ b ∈ A, N a := by simp
      _ = ∑ b ∈ A, N b := Finset.sum_congr rfl fun b hb => eqN a b ha hb
      _ = ∑ π : T ≃ B, ∑ b ∈ A, if fhPick A hA π = b then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        have hm (π : T ≃ B) := (fhPick_spec A hA π).1
        simp [hm]
  have expand (π : T ≃ B) : w (fhPick A hA π) =
      ∑ b ∈ A, (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
    simp [ite_mul, (fhPick_spec A hA π).1]
  calc
    _ = (A.card : ℝ) * ∑ π : T ≃ B, ∑ b ∈ A,
          (if fhPick A hA π = b then (1 : ℝ) else 0) * w b := by
      apply congrArg ((A.card : ℝ) * ·)
      exact Finset.sum_congr rfl fun π _ => expand π
    _ = ∑ b ∈ A, (A.card : ℝ) * (N b * w b) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [N]
      rw [Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [← mul_assoc, hN b hb]

noncomputable def fhLabel {T : Type*} (σ : T → Bool) (a : T) : ℝ :=
  if σ a then 1 else -1

private theorem fhLabel_ortho {T : Type*} [Fintype T] [DecidableEq T] (a b : T) :
    (∑ σ : T → Bool, fhLabel σ a * fhLabel σ b) =
      if a = b then (Fintype.card (T → Bool) : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    have h (σ : T → Bool) : fhLabel σ a * fhLabel σ a = 1 := by
      cases hσ : σ a <;> norm_num [fhLabel, hσ]
    simp [h]
  · let F (σ : T → Bool) := Function.update σ a (!(σ a))
    have inv : Function.Involutive F := by
      intro σ
      funext j
      by_cases hj : j = a
      · subst j
        simp [F]
      · simp [F, hj]
    let e : (T → Bool) ≃ (T → Bool) := ⟨F, F, inv, inv⟩
    have flip (σ : T → Bool) : fhLabel (F σ) a * fhLabel (F σ) b =
        -(fhLabel σ a * fhLabel σ b) := by
      cases ha : σ a <;> cases hb : σ b <;> norm_num [F, fhLabel, ha, hb, Ne.symm hab]
    have H := e.sum_comp (fun σ => fhLabel σ a * fhLabel σ b)
    change (∑ σ : T → Bool, fhLabel (F σ) a * fhLabel (F σ) b) = _ at H
    simp only [flip, Finset.sum_neg_distrib] at H
    rw [if_neg hab]
    linarith only [H]

noncomputable def fhGram {T X : Type*} [Fintype T] (f : T → X → ℝ) (x y : X) : ℝ :=
  ∑ t, f t x * f t y

noncomputable def fhPrioritySample {X T B : Type*} [LinearOrder B]
    (A : X → Finset T) (hA : ∀ x, (A x).Nonempty) (s : T → X → ℝ)
    (z : (T ≃ B) × (T → Bool)) (x : X) : ℝ :=
  let t := fhPick (A x) (hA x) z.1
  fhLabel z.2 t * s t x

private theorem fhPriorityPair {X T B : Type*} [Fintype T] [DecidableEq T]
    [Fintype B] [LinearOrder B] (A : X → Finset T) (hA : ∀ x, (A x).Nonempty)
    (s : T → X → ℝ) (x y : X) :
    ((A x ∪ A y).card : ℝ) * fhGram (fhPrioritySample (B := B) A hA s) x y =
      (Fintype.card (T ≃ B) : ℝ) * (Fintype.card (T → Bool) : ℝ) *
        ∑ t ∈ A x ∩ A y, s t x * s t y := by
  classical
  let U := A x ∪ A y
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := hA x
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
  let W (t : T) := if t ∈ A x ∩ A y then s t x * s t y else 0
  let L : ℝ := Fintype.card (T → Bool)
  let F := fhPrioritySample (B := B) A hA s
  have single (π : T ≃ B) : (∑ σ : T → Bool, F (π, σ) x * F (π, σ) y) =
      L * W (fhPick U hU π) := by
    let a := fhPick (A x) (hA x) π
    let b := fhPick (A y) (hA y) π
    let z := fhPick U hU π
    have am : a ∈ A x := (fhPick_spec (A x) (hA x) π).1
    have bm : b ∈ A y := (fhPick_spec (A y) (hA y) π).1
    have zm : z ∈ A x ∪ A y := (fhPick_spec U hU π).1
    have ha (h : z ∈ A x) : a = z :=
      fhPick_unique (A x) (hA x) π h fun t ht =>
        (fhPick_spec U hU π).2 t (Finset.mem_union.mpr (Or.inl ht))
    have hb (h : z ∈ A y) : b = z :=
      fhPick_unique (A y) (hA y) π h fun t ht =>
        (fhPick_spec U hU π).2 t (Finset.mem_union.mpr (Or.inr ht))
    calc
      _ = (∑ σ : T → Bool, fhLabel σ a * fhLabel σ b) * (s a x * s b y) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        change (fhLabel σ a * s a x) * (fhLabel σ b * s b y) = _
        ring
      _ = L * W z := by
        rw [fhLabel_ortho]
        by_cases hj : z ∈ A x ∩ A y
        · obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hj
          simp only [ha h₁, hb h₂, if_true, W, if_pos hj, L]
        · have hn : a ≠ b := by
            intro eq
            apply hj
            rcases Finset.mem_union.mp zm with h | h
            · exact Finset.mem_inter.mpr ⟨h, by rw [← ha h, eq]; exact bm⟩
            · exact Finset.mem_inter.mpr ⟨by rw [← hb h, ← eq]; exact am, h⟩
          simp only [if_neg hn, W, if_neg hj, zero_mul, mul_zero]
  have Wsum : (∑ t ∈ U, W t) = ∑ t ∈ A x ∩ A y, s t x * s t y := by
    have hu : U.filter (fun t => t ∈ A x ∩ A y) = A x ∩ A y := by
      ext t
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hz =>
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1), hz⟩⟩
    dsimp only [W]
    rw [← Finset.sum_filter, hu]
  change (U.card : ℝ) * (∑ z, F z x * F z y) = _
  rw [Fintype.sum_prod_type]
  change (U.card : ℝ) * (∑ π : T ≃ B, ∑ σ : T → Bool, F (π, σ) x * F (π, σ) y) = _
  simp_rw [single]
  rw [← Finset.mul_sum, mul_left_comm, fhFirst_weighted, Wsum]
  dsimp only [L]
  ring

noncomputable def fhProbe {X : Type*} [Fintype X] (w : X → ℝ) (K : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x * w y * K x y

private theorem fhProbe_scale {X : Type*} [Fintype X] (w : X → ℝ)
    (b : ℝ) (K : X → X → ℝ) :
    fhProbe w (fun x y => b * K x y) = b * fhProbe w K := by
  unfold fhProbe
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem fhProbe_add {X : Type*} [Fintype X] (w : X → ℝ)
    (K H : X → X → ℝ) :
    fhProbe w (fun x y => K x y + H x y) = fhProbe w K + fhProbe w H := by
  simp only [fhProbe, mul_add, Finset.sum_add_distrib]

private theorem fhProbe_sum {X T : Type*} [Fintype X] [Fintype T] (w : X → ℝ)
    (H : T → X → X → ℝ) :
    fhProbe w (fun x y => ∑ t, H t x y) = ∑ t, fhProbe w (H t) := by
  unfold fhProbe
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x, ∑ t, ∑ y, w x * w y * H t x y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem fhProbe_gram {X T : Type*} [Fintype X] [Fintype T]
    (w : X → ℝ) (f : T → X → ℝ) :
    fhProbe w (fhGram f) = ∑ t, (∑ x, w x * f t x)^2 := by
  unfold fhGram
  rw [fhProbe_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold fhProbe
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem fhCenteredFirstHitIdentity {X T Ω : Type*}
    [Fintype X] [Fintype T] [DecidableEq T] [Nonempty T] [Fintype Ω]
    (A : X → Finset T) (s : T → X → ℝ) (F : Ω → X → ℝ) (M L : ℝ)
    (hM : ∀ x, ((A x).card : ℝ) = M)
    (hPair : ∀ x y, ((A x ∪ A y).card : ℝ) * fhGram F x y =
      L * ∑ t ∈ A x ∩ A y, s t x * s t y)
    (w : X → ℝ) :
    let μ := M / (Fintype.card T : ℝ)
    (2*M - M*μ) * (∑ z, (∑ x, w x * F z x)^2) =
      L * (∑ t, (∑ x, w x * (if t ∈ A x then s t x else 0))^2) +
      ∑ t : T, ∑ z : Ω,
        (∑ x, w x * (((if t ∈ A x then (1 : ℝ) else 0) - μ) * F z x))^2 := by
  classical
  let N : ℝ := Fintype.card T
  let μ := M/N
  let a (t : T) (x : X) : ℝ := if t ∈ A x then 1 else 0
  let b (t : T) (x : X) := a t x - μ
  let g (t : T) (x : X) := if t ∈ A x then s t x else 0
  have hn : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card T ≠ 0)
  have hμ : N*μ = M := by dsimp only [μ]; field_simp [hn]
  have filterSelf (S : Finset T) : (Finset.univ.filter fun t => t ∈ S) = S := by
    ext t
    simp
  have asum (x : X) : (∑ t, a t x) = M := by
    dsimp only [a]
    rw [← Finset.sum_filter, filterSelf]
    simpa using hM x
  have prodMask (x y : X) (t : T) :
      a t x * a t y = if t ∈ A x ∩ A y then 1 else 0 := by
    by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [a, hx, hy]
  have agram (x y : X) : fhGram a x y = ((A x ∩ A y).card : ℝ) := by
    unfold fhGram
    simp_rw [prodMask]
    rw [← Finset.sum_filter, filterSelf]
    simp
  have ggram (x y : X) : fhGram g x y = ∑ t ∈ A x ∩ A y, s t x * s t y := by
    have e (t : T) : g t x * g t y =
        if t ∈ A x ∩ A y then s t x * s t y else 0 := by
      by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [g, hx, hy]
    unfold fhGram
    simp_rw [e]
    rw [← Finset.sum_filter, filterSelf]
  have center (x y : X) : fhGram b x y = fhGram a x y - M*μ := by
    have e (t : T) : b t x * b t y =
        a t x * a t y - a t x * μ - a t y * μ + μ^2 := by dsimp only [b]; ring
    simp only [fhGram, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, asum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ + N*μ^2 = _
    linear_combination μ * hμ
  let V (t : T) (z : Ω) (x : X) := b t x * F z x
  have vgram (t : T) (x y : X) : fhGram (V t) x y = (b t x*b t y) * fhGram F x y := by
    unfold fhGram
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [V]
    ring
  have point (x y : X) : (2*M-M*μ) * fhGram F x y =
      L * fhGram g x y + ∑ t, fhGram (V t) x y := by
    simp_rw [vgram]
    rw [← Finset.sum_mul]
    change _ = L * fhGram g x y + fhGram b x y * fhGram F x y
    rw [center, agram, ggram]
    have hcard : ((A x ∪ A y).card : ℝ) + ((A x ∩ A y).card : ℝ) =
        ((A x).card : ℝ) + ((A y).card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter (A x) (A y)
    rw [hM x, hM y] at hcard
    linear_combination hPair x y - fhGram F x y * hcard
  have kernel := congrArg (fhProbe w) (funext fun x => funext (point x))
  simp only [fhProbe_add, fhProbe_scale, fhProbe_sum, fhProbe_gram] at kernel
  exact kernel

theorem fhFirstHitProjection {X T B : Type*}
    [Fintype X] [Fintype T] [DecidableEq T] [Nonempty T] [Fintype B] [LinearOrder B]
    (A : X → Finset T) (hA : ∀ x, (A x).Nonempty) (s : T → X → ℝ)
    (M : ℝ) (hM : ∀ x, ((A x).card : ℝ) = M) (w : X → ℝ) :
    (Fintype.card (T ≃ B) : ℝ) * (Fintype.card (T → Bool) : ℝ) *
      (∑ t, (∑ x, w x * (if t ∈ A x then s t x else 0))^2) ≤
    (2*M - M*(M/(Fintype.card T : ℝ))) *
      ∑ z : (T ≃ B) × (T → Bool), (∑ x, w x * fhPrioritySample A hA s z x)^2 := by
  classical
  rw [fhCenteredFirstHitIdentity A s (fhPrioritySample (B := B) A hA s) M _
    hM (fhPriorityPair (B := B) A hA s) w]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun z _ => sq_nonneg _)
```
