```lean
namespace BernsteinSim

private def flip {n : ℕ} (i : Fin n) (x : Cube (Fin n)) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

private def flipEquiv {n : ℕ} (i : Fin n) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun := flip i
  invFun := flip i
  left_inv x := by funext j; by_cases h : j = i <;> simp [flip, h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [flip, h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem sign_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem cross {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∑ x : Cube (Fin n), sign (x i) * sign (x j)) = 0 := by
  have e := (flipEquiv i).sum_comp (fun x => sign (x i) * sign (x j))
  have hh (x : Cube (Fin n)) :
      sign (flipEquiv i x i) * sign (flipEquiv i x j) = -(sign (x i) * sign (x j)) := by
    change sign (flip i x i) * sign (flip i x j) = _
    simp [flip, hij.symm, sign_not]
  simp only [hh, Finset.sum_neg_distrib] at e
  linarith

noncomputable def score {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

private theorem score_sq (n : ℕ) :
    (∑ x : Cube (Fin n), (score x)^2) = (Fintype.card (Cube (Fin n)) : ℝ) * n := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube (Fin n), sign (x i) * sign (x j) := by
      simp only [score, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [sign_self]
      · simp [h, cross i j h]
    _ = _ := by simp [mul_comm]

private theorem av_congr {α : Type*} {a b : Fintype α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) : @average α a f = @average α b g := by
  cases Subsingleton.elim a b
  rw [funext h]

theorem singleton_as_score {n : ℕ} (f : Cube (Fin n) → ℝ) :
    singletonSum f = average (fun x => f x * score x) := by
  have hs (i : Fin n) : fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
    unfold fourierCoeff
    apply av_congr
    intro x
    simp [character]
  simp only [singletonSum, hs, average, score]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem score_bound {m : ℕ} (s : Cube (Fin m) → ℝ)
    (hs : ∀ x, -1 ≤ s x ∧ s x ≤ 1) : |singletonSum s| ≤ Real.sqrt m := by
  have hff : (∑ x : Cube (Fin m), (s x)^2) ≤ (Fintype.card (Cube (Fin m)) : ℝ) := calc
    _ ≤ ∑ _x : Cube (Fin m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨hl, hu⟩ := hs x
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + s x by linarith)]
    _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s score
  rw [score_sq] at hcs
  have hu := hcs.trans (mul_le_mul_of_nonneg_right hff (by positivity))
  have hN : 0 < (Fintype.card (Cube (Fin m)) : ℝ) := by positivity
  have hsq : (singletonSum s)^2 ≤ (m : ℝ) := by
    rw [singleton_as_score, average, ← div_eq_inv_mul, div_pow, div_le_iff₀ (sq_pos_of_pos hN)]
    nlinarith only [hu]
  calc
    _ = Real.sqrt ((singletonSum s)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

noncomputable def biasMean {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) : ℝ :=
  average fun x => f x * ∏ i, (1 + t * sign (x i))

private theorem sum_deriv {α : Type*} (S : Finset α) (F : α → ℝ → ℝ) (d : α → ℝ)
    (hf : ∀ i ∈ S, HasDerivAt (F i) (d i) 0) :
    HasDerivAt (fun t => ∑ i ∈ S, F i t) (∑ i ∈ S, d i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem prod_deriv {n : ℕ} (S : Finset (Fin n)) (x : Cube (Fin n)) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ S, (1 + t * sign (x i))) (∑ i ∈ S, sign (x i)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | @insert i S hi ih =>
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (sign (x i)))
    have hm := h.mul ih
    first
    | change HasDerivAt (fun t : ℝ => (1 + t * sign (x i)) *
          ∏ j ∈ S, (1 + t * sign (x j))) _ 0 at hm
      simpa [hi, Pi.add_apply, Pi.mul_apply] using hm
    | simpa [hi, Pi.add_def, Pi.mul_def] using hm

theorem bias_deriv {n : ℕ} (f : Cube (Fin n) → ℝ) :
    HasDerivAt (biasMean f) (singletonSum f) 0 := by
  rw [singleton_as_score]
  unfold biasMean average
  apply HasDerivAt.const_mul
  apply sum_deriv
  intro x _
  exact (prod_deriv Finset.univ x).const_mul _

set_option maxHeartbeats 2000000 in
theorem simulation_bound {n m : ℕ} (f : Cube (Fin n) → ℝ) (s : Cube (Fin m) → ℝ)
    (hs : ∀ x, -1 ≤ s x ∧ s x ≤ 1)
    (he : (fun t : ℝ => biasMean f (t / 2)) =ᶠ[nhds 0] biasMean s) :
    |singletonSum f| ≤ 2 * Real.sqrt m := by
  have h0 : HasDerivAt (biasMean f) (singletonSum f) ((0 : ℝ) / 2) := by
    simpa only [zero_div] using bias_deriv f
  have hinner : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const 2
  have chain := h0.comp 0 hinner
  have hd : HasDerivAt (fun t : ℝ => biasMean f (t / 2)) (singletonSum f * (1 / 2)) 0 :=
    chain
  have hv := (hd.congr_of_eventuallyEq he.symm).unique (bias_deriv s)
  have hb := score_bound s hs
  rw [← hv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb
  linarith only [hb]

private def heads {m : ℕ} (x : Cube (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i = false

private def pointOf {m : ℕ} (s : Finset (Fin m)) : Cube (Fin m) :=
  fun i => if i ∈ s then false else true

private theorem heads_point {m : ℕ} (s : Finset (Fin m)) : heads (pointOf s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [heads, pointOf, h]

private def headEquiv (m : ℕ) : Finset (Fin m) ≃ Cube (Fin m) where
  toFun := pointOf
  invFun := heads
  left_inv := heads_point
  right_inv x := by funext i; cases h : x i <;> simp [pointOf, heads, h]

private theorem prod_point {m : ℕ} (s : Finset (Fin m)) (t : ℝ) :
    (∏ i, (1 + t * sign (pointOf s i))) = (1 + t)^s.card * (1 - t)^(m - s.card) := by
  have e (i : Fin m) : 1 + t * sign (pointOf s i) =
      if i ∈ s then 1 + t else 1 - t := by
    by_cases h : i ∈ s <;> simp [pointOf, h, sign, sub_eq_add_neg]
  have hp : (Finset.univ.filter fun i => i ∈ s) = s := by ext i; simp
  have hn : (Finset.univ.filter fun i => i ∉ s) = sᶜ := by ext i; simp
  simp only [e, Finset.prod_ite, hp, hn, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

noncomputable def bernsteinMean (m : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card (Cube (Fin m)) : ℝ)⁻¹ *
    ∑ r ∈ Finset.range (m + 1), m.choose r •
      ((2 * b r - 1) * ((1 + t)^r * (1 - t)^(m - r)))

private theorem bias_heads {m : ℕ} (b : ℕ → ℝ) (t : ℝ) :
    biasMean (fun x : Cube (Fin m) => 2 * b (heads x).card - 1) t = bernsteinMean m b t := by
  unfold biasMean average bernsteinMean
  apply congrArg ((Fintype.card (Cube (Fin m)) : ℝ)⁻¹ * ·)
  rw [← (headEquiv m).sum_comp (fun x : Cube (Fin m) =>
    (2 * b (heads x).card - 1) * ∏ i, (1 + t * sign (x i)))]
  change (∑ s : Finset (Fin m), (2 * b (heads (pointOf s)).card - 1) *
    ∏ i, (1 + t * sign (pointOf s i))) = _
  simp only [heads_point, prod_point]
  have hu : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext s; simp
  simpa only [hu, Finset.card_univ, Fintype.card_fin] using
    (Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin m)))
      (fun r => (2 * b r - 1) * ((1 + t)^r * (1 - t)^(m - r))))

theorem bernstein_bound {n m : ℕ} (f : Cube (Fin n) → ℝ) (b : ℕ → ℝ)
    (hb : ∀ r ≤ m, 0 ≤ b r ∧ b r ≤ 1)
    (he : (fun t : ℝ => biasMean f (t / 2)) =ᶠ[nhds 0] bernsteinMean m b) :
    |singletonSum f| ≤ 2 * Real.sqrt m := by
  have hfun : bernsteinMean m b = biasMean (fun x : Cube (Fin m) => 2 * b (heads x).card - 1) :=
    funext fun t => (bias_heads b t).symm
  rw [hfun] at he
  refine simulation_bound f _ ?_ he
  intro x
  have hcard : (heads x).card ≤ m := by
    simpa using Finset.card_le_card (Finset.subset_univ (heads x))
  obtain ⟨hl, hu⟩ := hb _ hcard
  constructor <;> linarith

end BernsteinSim
```
