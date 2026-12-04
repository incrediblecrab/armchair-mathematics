```lean
namespace FlatCharge

noncomputable def meanOn {α : Type*} (s : Finset α) (g : α → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ x ∈ s, g x

noncomputable def varOn {α : Type*} (s : Finset α) (T : α → ℝ) : ℝ :=
  meanOn s (fun x => T x ^ 2) - (meanOn s T)^2

noncomputable def mass {α : Type*} [Fintype α] (s : Finset α) (w : ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * w * s.card

private theorem mean_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    meanOn s (fun _ => c) = c := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simp [meanOn, nsmul_eq_mul, ← mul_assoc, hc]

private theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hc]

private theorem mix {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (A : κ → Finset α) (w : κ → ℝ) (hn : ∀ k, (A k).Nonempty)
    (hc : ∀ x, (∑ k, if x ∈ A k then w k else 0) = 1) (g : α → ℝ) :
    (∑ k, mass (A k) (w k) * meanOn (A k) g) = average g := by
  have hcard (k : κ) : ((A k).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (hn k)).ne'
  have hex (k : κ) : w k * (∑ x ∈ A k, g x) =
      ∑ x : α, (if x ∈ A k then w k else 0) * g x := by
    rw [Finset.mul_sum]
    simp [ite_mul, ← Finset.sum_filter]
  calc
    _ = (Fintype.card α : ℝ)⁻¹ * ∑ k, w k * ∑ x ∈ A k, g x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold mass meanOn
      field_simp [hcard k] <;> ring
    _ = average g := by
      unfold average
      congr 1
      simp_rw [hex]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hc, one_mul]

theorem total_charge {α κ : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [Fintype κ]
    (A : κ → Finset α) (w : κ → ℝ) (hn : ∀ k, (A k).Nonempty)
    (hc : ∀ x, (∑ k, if x ∈ A k then w k else 0) = 1) (T : α → ℝ) :
    (∑ k, mass (A k) (w k) * (average (fun x => T x ^ 2) - varOn (A k) T)) =
    ∑ k, mass (A k) (w k) * (meanOn (A k) T)^2 := by
  have h1 := mix A w hn hc (fun _ => (1 : ℝ))
  simp only [mean_const (hn _), mul_one, avg_const] at h1
  simp only [varOn, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, h1, one_mul, mix A w hn hc]
  ring

theorem monochromatic_bound {α κ : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [Fintype κ]
    (A : κ → Finset α) (w : κ → ℝ) (hn : ∀ k, (A k).Nonempty)
    (hw : ∀ k, 0 ≤ w k) (hc : ∀ x, (∑ k, if x ∈ A k then w k else 0) = 1)
    (f T : α → ℝ) (z : κ → ℝ) (hz : ∀ k x, x ∈ A k → f x = z k) :
    (average (fun x => f x * T x))^2 ≤
      average (fun x => f x ^ 2) *
        ∑ k, mass (A k) (w k) * (average (fun x => T x ^ 2) - varOn (A k) T) := by
  let p (k : κ) := mass (A k) (w k)
  let m (k : κ) := meanOn (A k) T
  have hp (k) : 0 ≤ p k := by
    dsimp [p, mass]
    exact mul_nonneg (mul_nonneg (by positivity) (hw k)) (by positivity)
  have ht (k) : meanOn (A k) (fun x => f x * T x) = z k * m k := by
    unfold m meanOn
    have e : (∑ x ∈ A k, f x * T x) = z k * ∑ x ∈ A k, T x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [hz k x hx]
    rw [e]
    ring
  have hf (k) : meanOn (A k) (fun x => f x ^ 2) = z k ^ 2 := by
    calc
      _ = meanOn (A k) (fun _ => z k ^ 2) := by
        unfold meanOn
        congr 1
        exact Finset.sum_congr rfl fun x hx =>
          congrArg (fun t : ℝ => t ^ 2) (hz k x hx)
      _ = _ := mean_const (hn k) _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => Real.sqrt (p k) * z k) (fun k => Real.sqrt (p k) * m k)
  have e (k) : Real.sqrt (p k) * z k * (Real.sqrt (p k) * m k) =
      p k * (z k * m k) := by
    calc
      _ = (Real.sqrt (p k))^2 * (z k * m k) := by ring
      _ = _ := by rw [Real.sq_sqrt (hp k)]
  simp only [e, mul_pow, Real.sq_sqrt (hp _)] at cs
  rw [total_charge A w hn hc, ← mix A w hn hc (fun x => f x * T x),
    ← mix A w hn hc (fun x => f x ^ 2)]
  simpa only [ht, hf] using cs

noncomputable def total {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

private def flip {n : ℕ} (i : Fin n) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem sign_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem raw_pair {n : ℕ} (i j : Fin n) :
    (∑ x : Cube (Fin n), sign (x i) * sign (x j)) =
      if i = j then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [sign_self]
  rw [if_neg hij]
  let g (x : Cube (Fin n)) := sign (x i) * sign (x j)
  have he (x) : g (flip i x) = -g x := by
    change sign (if i = i then !(x i) else x i) * sign (if j = i then !(x j) else x j) = _
    simp [Ne.symm hij, sign_not, g]
  have h := Equiv.sum_comp (flip i) g
  simp_rw [he] at h
  rw [Finset.sum_neg_distrib] at h
  change (∑ x, g x) = 0
  linarith only [h]

theorem total_second (n : ℕ) : average (fun x : Cube (Fin n) => total x ^ 2) = n := by
  have ex : (∑ x : Cube (Fin n), total x ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube (Fin n), sign (x i) * sign (x j) := by
    simp_rw [total, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  unfold average
  rw [ex]
  simp_rw [raw_pair]
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  have e (i : Fin n) : (∑ j : Fin n,
      if i = j then (Fintype.card (Cube (Fin n)) : ℝ) else 0) =
      (Fintype.card (Cube (Fin n)) : ℝ) := by simp
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hc, mul_one]

private theorem average_irrel {α : Type*} (i j : Fintype α) (g h : α → ℝ)
    (e : ∀ x, g x = h x) : @average α i g = @average α j h := by
  have hij : i = j := Subsingleton.elim _ _
  subst j
  exact congrArg (@average α i) (funext e)

private theorem sum_averages {α ι : Type*} (j : Fintype α) [Fintype ι]
    (g : ι → α → ℝ) :
    (∑ i, @average α j (g i)) = @average α j (fun x => ∑ i, g i x) := by
  unfold average
  rw [← Finset.mul_sum, Finset.sum_comm]

set_option maxHeartbeats 1500000 in
private theorem singleton_id {n : ℕ} (f : Cube (Fin n) → ℝ) :
    singletonSum f = average (fun x => f x * total x) := by
  classical
  let J : Fintype (Cube (Fin n)) := inferInstance
  let g (i : Fin n) (x : Cube (Fin n)) := f x * sign (x i)
  calc
    _ = ∑ i : Fin n, @average _ J (g i) := by
      unfold singletonSum
      apply Finset.sum_congr rfl
      intro i _
      unfold fourierCoeff
      apply average_irrel
      intro x
      simp only [character, Finset.prod_singleton, g]
    _ = @average _ J (fun x => ∑ i, g i x) := sum_averages J g
    _ = _ := by
      apply average_irrel
      intro x
      simp only [g, total, Finset.mul_sum]

theorem singleton_cover_bound {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Finset (Cube (Fin n))) (w : κ → ℝ) (hn : ∀ k, (A k).Nonempty)
    (hw : ∀ k, 0 ≤ w k) (hc : ∀ x, (∑ k, if x ∈ A k then w k else 0) = 1)
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (z : κ → ℝ)
    (hz : ∀ k x, x ∈ A k → f x = z k) :
    (singletonSum f)^2 ≤ ∑ k, mass (A k) (w k) * ((n : ℝ) - varOn (A k) total) := by
  have e : (fun x => (f x)^2) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  rw [singleton_id]
  simpa only [e, total_second, avg_const, one_mul] using
    monochromatic_bound A w hn hw hc f total z hz

end FlatCharge
```
