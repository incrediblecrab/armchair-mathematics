```lean
namespace BiasJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def jet (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    fourierCoeff f (s ∪ u) * ∏ i ∈ u, b i

noncomputable def weight (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, (1 - (b i)^2)

private noncomputable def tile (b : ι → ℝ) (s : Finset ι) (x : Cube ι) : ℝ :=
  character s x * ∏ i ∈ Finset.univ \ s, (1 + b i * sign (x i))

private theorem coeff_with (f : Cube ι → ℝ) (s : Finset ι) (I : Fintype (Cube ι)) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun J : Fintype (Cube ι) =>
    @average (Cube ι) J (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem transpose_sum {α β : Type*} [Fintype α] (c : ℝ) (U : Finset β)
    (v : β → α → ℝ) (w : β → ℝ) :
    (∑ u ∈ U, (c * ∑ x, v u x) * w u) =
      c * ∑ x, ∑ u ∈ U, v u x * w u := by
  calc
    _ = ∑ u ∈ U, c * ∑ x, v u x * w u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_mul, mul_assoc]
    _ = c * ∑ u ∈ U, ∑ x, v u x * w u := (Finset.mul_sum ..).symm
    _ = _ := congrArg (fun z : ℝ => c*z) Finset.sum_comm

set_option maxHeartbeats 1500000 in
private theorem jet_raw (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) :
    jet f b s = (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, f x * tile b s x := by
  classical
  have row (x : Cube ι) :
      f x * tile b s x =
        ∑ u ∈ (Finset.univ \ s).powerset,
          (f x * character (s ∪ u) x) * ∏ i ∈ u, b i := by
    unfold tile
    rw [Finset.prod_one_add]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hd : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro i his hiu
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hu) hiu)).2 his
    simp only [character, Finset.prod_union hd, Finset.prod_mul_distrib]
    ring
  have h (t : Finset ι) : fourierCoeff f t =
      (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x : Cube ι, f x * character t x :=
    coeff_with f t (inferInstance : Fintype (Cube ι))
  simp only [jet, h, row]
  exact transpose_sum _ _ (fun u x => f x * character (s ∪ u) x)
    (fun u => ∏ i ∈ u, b i)

private theorem kernel (b : ι → ℝ) (x y : Cube ι) :
    (∑ s : Finset ι, weight b s * (tile b s x * tile b s y)) =
      if y = x then (Fintype.card (Cube ι) : ℝ) * CylinderCharge.density b x
      else 0 := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, ((1 - (b i)^2) * sign (x i) * sign (y i) +
          (1 + b i * sign (x i)) * (1 + b i * sign (y i))) := by
      rw [Finset.prod_add, hp]
      apply Finset.sum_congr rfl
      intro s _
      simp only [weight, tile, character, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      by_cases h : y = x
      · subst y
        rw [if_pos rfl]
        have bit (i : ι) :
            (1 - (b i)^2) * sign (x i) * sign (x i) +
              (1 + b i * sign (x i)) * (1 + b i * sign (x i)) =
              2 * (1 + b i * sign (x i)) := by
          cases e : x i <;> simp [sign, e] <;> ring
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          CylinderCharge.density]
        have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
          simp [Cube, Fintype.card_pi]
        rw [hc]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! he
          exact h (funext he)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases ex : x i <;> cases ey : y i <;>
          simp [ex, ey] at hi <;> simp [sign, ex, ey] <;> ring

theorem polarized_energy (f g : Cube ι → ℝ) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s * jet g b s)) =
      average (fun x => f x * g x * CylinderCharge.density b x) := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have expand (s : Finset ι) :
      weight b s * ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) =
      ∑ x, ∑ y, (f x * g y) * (weight b s * (tile b s x * tile b s y)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have diag :
      (∑ s : Finset ι, weight b s *
        ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y)) =
      c * ∑ x, f x * g x * CylinderCharge.density b x := by
    calc
      _ = ∑ s : Finset ι, ∑ x, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_congr rfl (fun s _ => expand s)
      _ = ∑ x, ∑ s : Finset ι, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_comm
      _ = ∑ x, ∑ y, (f x * g y) *
            ∑ s : Finset ι, weight b s * (tile b s x * tile b s y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ x, (f x * g x) * (c * CylinderCharge.density b x) := by
        simp [kernel, mul_ite, c]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  calc
    _ = c⁻¹ ^ 2 * ∑ s : Finset ι, weight b s *
          ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [jet_raw, c]
      ring
    _ = _ := by
      rw [diag]
      change c⁻¹ ^ 2 * (c * _) = c⁻¹ * _
      rw [pow_two, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

theorem boolean_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s)^2) = 1 := by
  have hs (x : Cube ι) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  calc
    _ = average (CylinderCharge.density b) := by
      simpa only [pow_two, hs, one_mul] using polarized_energy f f b
    _ = 1 := by
      simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)

theorem mass_sq (f : Cube ι → ℝ) (hf : IsBoolean f) :
    (∑ s : Finset ι, (fourierCoeff f s)^2) = 1 := by
  classical
  have origin (s : Finset ι) : jet f (fun _ => 0) s = fourierCoeff f s := by
    unfold jet
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro u hu hn
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      rw [Finset.prod_eq_zero hi (by rfl : (0 : ℝ) = 0), mul_zero]
    · simp
  simpa [weight, origin] using boolean_energy f hf (fun _ => 0)

noncomputable def layer (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    if u.card = k then fourierCoeff f (s ∪ u) * ∏ i ∈ u, r i else 0

private noncomputable def jp (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) :
    Polynomial ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    Polynomial.monomial u.card (fourierCoeff f (s ∪ u) * ∏ i ∈ u, r i)

private noncomputable def wp (r : ι → ℝ) (s : Finset ι) : Polynomial ℝ :=
  ∏ i ∈ s, (1 - Polynomial.monomial 2 ((r i)^2))

private theorem jeval (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (t : ℝ) :
    Polynomial.evalRingHom t (jp f r s) = jet f (fun i => t * r i) s := by
  unfold jp jet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change Polynomial.eval t (Polynomial.monomial u.card _) = _
  rw [Polynomial.eval_monomial, Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  ring

private theorem weval (r : ι → ℝ) (s : Finset ι) (t : ℝ) :
    Polynomial.evalRingHom t (wp r s) = weight (fun i => t * r i) s := by
  unfold wp weight
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, map_one]
  change 1 - Polynomial.eval t (Polynomial.monomial 2 _) = _
  rw [Polynomial.eval_monomial]
  ring

private theorem csum {α : Type*} (U : Finset α) (v : α → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ U, v i).coeff k = ∑ i ∈ U, (v i).coeff k := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change (v i).coeff k + (∑ j ∈ s, v j).coeff k = _
    rw [ih]

private theorem jcoeff (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (jp f r s).coeff k = layer f r s k := by
  classical
  unfold jp layer
  rw [csum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u.card = k
  · subst k
    simp only [Polynomial.coeff_monomial, if_pos rfl]
  · simp only [Polynomial.coeff_monomial, if_neg h, if_neg (Ne.symm h)]

private theorem layer_zero (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) :
    layer f r s 0 = fourierCoeff f s := by
  classical
  simp [layer]

theorem layer_one_empty (f : Cube ι → ℝ) (r : ι → ℝ) :
    layer f r ∅ 1 = ∑ i, fourierCoeff f {i} * r i := by
  classical
  have hp : (Finset.univ \ (∅ : Finset ι)).powerset = Finset.univ := by ext; simp
  unfold layer
  rw [hp]
  have row (u : Finset ι) :
      (if u.card = 1 then fourierCoeff f (∅ ∪ u) * ∏ i ∈ u, r i else 0) =
      ∑ i : ι, if u = {i} then fourierCoeff f {i} * r i else 0 := by
    by_cases h : u.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp
    · have hn (i : ι) : u ≠ {i} := fun e => h (by simp [e])
      simp [h, hn]
  simp only [row]
  rw [Finset.sum_comm]
  simp

private theorem mzero (p q : Polynomial ℝ) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

private theorem mone (p q : Polynomial ℝ) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  calc
    _ = ∑ a ∈ ({(0,1),(1,0)} : Finset (ℕ × ℕ)), p.coeff a.1 * q.coeff a.2 :=
      Finset.sum_congr (by decide) (fun _ _ => rfl)
    _ = _ := by simp

private theorem mtwo (p q : Polynomial ℝ) :
    (p*q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  calc
    _ = ∑ a ∈ ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)), p.coeff a.1 * q.coeff a.2 :=
      Finset.sum_congr (by decide) (fun _ _ => rfl)
    _ = _ := by simp <;> ring

private theorem cone (k : ℕ) :
    (1 : Polynomial ℝ).coeff k = if 0 = k then 1 else 0 := by
  change (Polynomial.monomial 0 (1 : ℝ)).coeff k = _
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp_all

private theorem csub (p q : Polynomial ℝ) (k : ℕ) :
    (p-q).coeff k = p.coeff k - q.coeff k := by first | rfl | simp

private theorem wcoeff (r : ι → ℝ) (s : Finset ι) :
    (wp r s).coeff 0 = 1 ∧ (wp r s).coeff 1 = 0 ∧
      (wp r s).coeff 2 = -(∑ i ∈ s, (r i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [wp, Finset.prod_empty, Finset.sum_empty, cone] <;> norm_num
  | @insert i s hi ih =>
    have step : wp r (insert i s) =
        (1 - Polynomial.monomial 2 ((r i)^2)) * wp r s := by simp [wp, hi]
    simp only [step, mzero, mone, mtwo, csub, cone, Polynomial.coeff_monomial,
      ih.1, ih.2.1, ih.2.2, Finset.sum_insert hi] <;> norm_num <;> ring

theorem quadratic_budget (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) :
    (∑ s : Finset ι, (layer f r s 1)^2) +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f r s 2) =
    ∑ s : Finset ι, (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
  classical
  have he : (∑ s : Finset ι, wp r s * (jp f r s)^2) = 1 := by
    apply Polynomial.funext
    intro t
    change Polynomial.evalRingHom t _ = Polynomial.evalRingHom t _
    simp only [map_sum, map_mul, map_pow, map_one, weval, jeval]
    exact boolean_energy f hf _
  have per (s : Finset ι) :
      (wp r s * (jp f r s)^2).coeff 2 =
        ((layer f r s 1)^2 + 2 * (fourierCoeff f s * layer f r s 2)) -
        (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
    obtain ⟨h₀,h₁,h₂⟩ := wcoeff r s
    rw [pow_two, mtwo]
    simp only [mzero, mone, mtwo, h₀, h₁, h₂, jcoeff, layer_zero]
    ring
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 2) he
  change (∑ s : Finset ι, wp r s * (jp f r s)^2).coeff 2 =
    (1 : Polynomial ℝ).coeff 2 at hc
  rw [csum, cone] at hc
  simp only [per, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, if_neg (by decide : ¬ (0 : ℕ) = 2)] at hc
  linarith only [hc]

theorem weighted_nested_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f r s 2) ≤
    ∑ s : Finset ι, (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2 := by
  classical
  have h := Finset.single_le_sum (f := fun s : Finset ι => (layer f r s 1)^2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ (∅ : Finset ι))
  rw [layer_one_empty] at h
  linarith only [h, quadratic_budget f hf r]

theorem weighted_cost_of_nonnegative_interference
    (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) (D : ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, (r i)^2) ≤ D)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f r s 2) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ D := by
  classical
  have hb : (∑ s : Finset ι, (∑ i ∈ s, (r i)^2) * (fourierCoeff f s)^2) ≤ D := by
    calc
      _ ≤ ∑ s : Finset ι, D * (fourierCoeff f s)^2 := by
        apply Finset.sum_le_sum
        intro s _
        by_cases h : fourierCoeff f s = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (cap s h) (sq_nonneg _)
      _ = D := by rw [← Finset.mul_sum, mass_sq f hf, mul_one]
  linarith only [weighted_nested_bound f hf r, hb, hn]

theorem sharp_of_nonnegative_interference (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f (fun _ => 1) s 2) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have h := weighted_cost_of_nonnegative_interference f hf (fun _ => 1)
    (fourierDegree f) (by
      intro s hs
      have hm : s.card ≤ fourierDegree f := by
        unfold fourierDegree
        exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      simpa using (show (s.card : ℝ) ≤ (fourierDegree f : ℝ) by exact_mod_cast hm)) hn
  have hh : (singletonSum f)^2 ≤ (fourierDegree f : ℝ) := by
    simpa [singletonSum] using h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))

end BiasJet
```
