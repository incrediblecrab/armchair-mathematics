```lean
noncomputable def fhProbe {X : Type*} [Fintype X] (w : X → ℝ)
    (K : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x * w y * K x y

noncomputable def fhGram {T X : Type*} [Fintype T] (f : T → X → ℝ)
    (x y : X) : ℝ :=
  ∑ t, f t x * f t y

private theorem fhProbe_scale {X : Type*} [Fintype X] (w : X → ℝ)
    (b : ℝ) (K : X → X → ℝ) :
    fhProbe w (fun x y => b * K x y) = b * fhProbe w K := by
  unfold fhProbe
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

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
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem fhCenteredFirstHitIdentity {X T Ω : Type*}
    [Fintype X] [Fintype T] [Nonempty T] [Fintype Ω]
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
  have asum (x : X) : (∑ t, a t x) = M := by
    dsimp only [a]
    rw [← Finset.sum_filter]
    simpa using hM x
  have prodMask (x y : X) (t : T) :
      a t x * a t y = if t ∈ A x ∩ A y then 1 else 0 := by
    by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [a, hx, hy]
  have agram (x y : X) : fhGram a x y = ((A x ∩ A y).card : ℝ) := by
    unfold fhGram
    simp_rw [prodMask]
    rw [← Finset.sum_filter]
    simp
  have ggram (x y : X) : fhGram g x y = ∑ t ∈ A x ∩ A y, s t x * s t y := by
    have e (t : T) : g t x * g t y =
        if t ∈ A x ∩ A y then s t x * s t y else 0 := by
      by_cases hx : t ∈ A x <;> by_cases hy : t ∈ A y <;> simp [g, hx, hy]
    unfold fhGram
    simp_rw [e]
    rw [← Finset.sum_filter]
    simp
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
```
