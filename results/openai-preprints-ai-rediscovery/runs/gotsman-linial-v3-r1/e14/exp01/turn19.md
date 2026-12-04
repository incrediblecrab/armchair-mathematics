```lean
noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

def fhBit (s x : Bool) : ℝ := if s then (if x then 1 else -1) else 1

noncomputable def fhChi {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ i, fhBit (s i) (x i)

noncomputable def fhLaw {n : ℕ} (p : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ s, p s * fhChi s x

private theorem fhMean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    fhMean (fun a => c * f a) = c * fhMean f := by
  unfold fhMean
  rw [← Finset.mul_sum]
  ring

private theorem fhMean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    fhMean (fun a => ∑ i, f i a) = ∑ i, fhMean (f i) := by
  unfold fhMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem fhMean_prod {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℝ) :
    fhMean (fun h : ι → α => ∏ i, f i (h i)) = ∏ i, fhMean (f i) := by
  classical
  have H : (∏ i, ∑ a, f i a) = ∑ h : ι → α, ∏ i, f i (h i) := by
    rw [Fintype.prod_sum]
  simp only [fhMean, ← H, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]

private theorem fhMaskOrthog {n : ℕ} (s r : Cube n) :
    fhMean (fun x => fhChi s x * fhChi r x) = if s = r then 1 else 0 := by
  classical
  have bit (a b : Bool) :
      fhMean (fun q : Bool => fhBit a q * fhBit b q) = if a = b then 1 else 0 := by
    cases a <;> cases b <;> norm_num [fhMean, Fintype.sum_bool, fhBit]
  calc
    _ = fhMean (fun x : Cube n => ∏ i, fhBit (s i) (x i) * fhBit (r i) (x i)) := by
      apply congrArg fhMean
      funext x
      exact Finset.prod_mul_distrib.symm
    _ = ∏ i, fhMean (fun q : Bool => fhBit (s i) q * fhBit (r i) q) :=
      fhMean_prod (fun i q => fhBit (s i) q * fhBit (r i) q)
    _ = _ := by
      simp only [bit]
      by_cases h : s = r
      · subst r
        simp
      · obtain ⟨i, hi⟩ : ∃ i, s i ≠ r i := by
          by_contra! h'
          exact h (funext h')
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem fhLaw_recover {n : ℕ} (p : Cube n → ℝ) (s : Cube n) :
    fhMean (fun x => fhLaw p x * fhChi s x) = p s := by
  classical
  have e (x : Cube n) : fhLaw p x * fhChi s x =
      ∑ r, p r * (fhChi r x * fhChi s x) := by
    simp only [fhLaw, Finset.sum_mul, mul_assoc]
  simp_rw [e]
  rw [fhMean_sum (fun r x => p r * (fhChi r x * fhChi s x))]
  simp_rw [fhMean_scale, fhMaskOrthog]
  simp [mul_ite]

private theorem fhLaw_injective {n : ℕ} : Function.Injective (@fhLaw n) := by
  intro p q h
  funext s
  simpa only [fhLaw_recover] using
    congrArg (fun F : Cube n → ℝ => fhMean (fun x => F x * fhChi s x)) h

def fhMaskXor {n : ℕ} (s r : Cube n) : Cube n := fun i => Bool.xor (s i) (r i)

private theorem fhXorTwice {n : ℕ} (s r : Cube n) :
    fhMaskXor s (fhMaskXor s r) = r := by
  funext i
  cases hs : s i <;> cases hr : r i <;> rfl_from_assumptions <;>
    simp [fhMaskXor, hs, hr]

private theorem fhXorChi {n : ℕ} (s r x : Cube n) :
    fhChi (fhMaskXor s r) x = fhChi s x * fhChi r x := by
  unfold fhChi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hs : s i <;> cases hr : r i <;> cases hx : x i <;>
    norm_num [fhBit, fhMaskXor, hs, hr, hx]

noncomputable def fhMaskConv {n : ℕ} (v p : Cube n → ℝ) (s : Cube n) : ℝ :=
  ∑ b, v b * p (fhMaskXor b s)

theorem fhLaw_conv {n : ℕ} (v p : Cube n → ℝ) (x : Cube n) :
    fhLaw (fhMaskConv v p) x = fhLaw v x * fhLaw p x := by
  classical
  have key (b : Cube n) : (∑ s, p (fhMaskXor b s) * fhChi s x) =
      fhChi b x * fhLaw p x := by
    let e : Cube n ≃ Cube n := ⟨fhMaskXor b, fhMaskXor b, fhXorTwice b, fhXorTwice b⟩
    have H := e.sum_comp (fun s => p (fhMaskXor b s) * fhChi s x)
    change (∑ r, p (fhMaskXor b (fhMaskXor b r)) * fhChi (fhMaskXor b r) x) = _ at H
    rw [← H]
    simp only [fhXorTwice, fhXorChi, fhLaw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  calc
    _ = ∑ s, ∑ b, v b * (p (fhMaskXor b s) * fhChi s x) := by
      simp only [fhLaw, fhMaskConv, Finset.sum_mul, mul_assoc]
    _ = ∑ b, v b * (∑ s, p (fhMaskXor b s) * fhChi s x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [key]
      change _ = (∑ b, v b * fhChi b x) * fhLaw p x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring

noncomputable def fhMaskWalk {n : ℕ} (v p : Cube n → ℝ) : ℕ → Cube n → ℝ
  | 0 => p
  | j+1 => fhMaskConv v (fhMaskWalk v p j)

-- For the translation completion, u is the squared spectrum of g divided by ρ,
-- v that of its activity indicator divided by ρ, and p the mean squared
-- spectrum of the completed sign. The hypothesis is the first-hit pair count
-- divided by ρ, evaluated at displacement x.
theorem fhGeometricFirstHit {n : ℕ} (u v p : Cube n → ℝ)
    (hpair : ∀ x, (2 - fhLaw v x) * fhLaw p x = fhLaw u x) (l : ℕ) (s : Cube n) :
    p s = (∑ j ∈ Finset.range l, (1/2 : ℝ)^(j+1) * fhMaskWalk v u j s) +
      (1/2 : ℝ)^l * fhMaskWalk v p l s := by
  classical
  have law2 (x : Cube n) : fhLaw (fun r => 2*p r) x = 2*fhLaw p x := by
    simp only [fhLaw, Finset.mul_sum, mul_assoc]
  have lawAdd (a b : Cube n → ℝ) (x : Cube n) :
      fhLaw (fun r => a r + b r) x = fhLaw a x + fhLaw b x := by
    simp only [fhLaw, add_mul, Finset.sum_add_distrib]
  have recEq : (fun r => 2*p r) = (fun r => u r + fhMaskConv v p r) := by
    apply fhLaw_injective
    funext x
    rw [law2, lawAdd, fhLaw_conv]
    linarith only [hpair x]
  have step (j : ℕ) (r : Cube n) : 2*fhMaskWalk v p j r =
      fhMaskWalk v u j r + fhMaskWalk v p (j+1) r := by
    induction j generalizing r with
    | zero => exact congrFun recEq r
    | succ j ih =>
      change 2*(∑ b, v b * fhMaskWalk v p j (fhMaskXor b r)) =
        (∑ b, v b * fhMaskWalk v u j (fhMaskXor b r)) +
        ∑ b, v b * fhMaskWalk v p (j+1) (fhMaskXor b r)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      linear_combination v b * ih (fhMaskXor b r)
  induction l with
  | zero => simp [fhMaskWalk]
  | succ l ih =>
    rw [Finset.sum_range_succ, pow_succ (1/2 : ℝ) l]
    have H := congrArg (fun z : ℝ => (1/2 : ℝ)^l * z) (step l s)
    linarith only [ih, H]

theorem fhWalkRemainderMass {n : ℕ} (v p : Cube n → ℝ)
    (hv : (∑ s, v s) = 1) (hp : (∑ s, p s) = 1) (l : ℕ) :
    (∑ s, (1/2 : ℝ)^l * fhMaskWalk v p l s) = (1/2 : ℝ)^l := by
  let e : Cube n := fun _ => true
  have chi (s : Cube n) : fhChi s e = 1 := by
    unfold fhChi
    apply Finset.prod_eq_one
    intro i _
    cases h : s i <;> simp [fhBit, e, h]
  have mass (q : Cube n → ℝ) : fhLaw q e = ∑ s, q s := by
    simp only [fhLaw, chi, mul_one]
  have walk (j : ℕ) : fhLaw (fhMaskWalk v p j) e = 1 := by
    induction j with
    | zero => exact (mass p).trans hp
    | succ j ih =>
      change fhLaw (fhMaskConv v (fhMaskWalk v p j)) e = 1
      rw [fhLaw_conv, mass v, hv, ih, one_mul]
  rw [← Finset.mul_sum, ← mass, walk, mul_one]
```
