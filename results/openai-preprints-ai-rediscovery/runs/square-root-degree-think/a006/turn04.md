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

private theorem cmono (a k : ℕ) (z : ℝ) :
    (Polynomial.monomial a z).coeff k = if a = k then z else 0 := by
  rw [Polynomial.coeff_monomial]
  by_cases h : a = k
  · subst k
    simp
  · first
    | solve | simp [Finsupp.single_apply, h, Ne.symm h]
    | rw [if_neg h]; exact Finsupp.single_eq_of_ne h
    | rw [if_neg h]; exact Finsupp.single_eq_of_ne (Ne.symm h)
    | split_ifs <;> simp_all

private theorem jcoeff (f : Cube ι → ℝ) (r : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (jp f r s).coeff k = layer f r s k := by
  unfold jp layer
  rw [csum]
  exact Finset.sum_congr rfl fun u _ => cmono u.card k _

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
  exact cmono 0 k 1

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
    simp only [step, mzero, mone, mtwo, csub, cone, cmono,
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

private theorem mean_le_cap (f : Cube ι → ℝ) (hf : IsBoolean f)
    (v : Finset ι → ℝ) (D : ℝ) (cap : ∀ s, fourierCoeff f s ≠ 0 → v s ≤ D) :
    (∑ s, v s * (fourierCoeff f s)^2) ≤ D := by
  classical
  calc
    _ ≤ ∑ s : Finset ι, D * (fourierCoeff f s)^2 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : fourierCoeff f s = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (cap s h) (sq_nonneg _)
    _ = D := by rw [← Finset.mul_sum, mass_sq f hf, mul_one]

theorem weighted_cost_of_nonnegative_interference
    (f : Cube ι → ℝ) (hf : IsBoolean f) (r : ι → ℝ) (D : ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, (r i)^2) ≤ D)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f r s 2) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ D := by
  linarith only [weighted_nested_bound f hf r, mean_le_cap f hf _ D cap, hn]

private theorem card_bound (f : Cube ι → ℝ) (s : Finset ι) (hs : fourierCoeff f s ≠ 0) :
    s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

theorem sharp_of_nonnegative_interference (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hn : 0 ≤ ∑ s : Finset ι, fourierCoeff f s * layer f (fun _ => 1) s 2) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have h := weighted_cost_of_nonnegative_interference f hf (fun _ => 1)
    (fourierDegree f) (by
      intro s hs
      have hm := card_bound f s hs
      simpa using (show (s.card : ℝ) ≤ (fourierDegree f : ℝ) by exact_mod_cast hm)) hn
  have hh : (singletonSum f)^2 ≤ (fourierDegree f : ℝ) := by
    simpa [singletonSum] using h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))

-- Count only extensions by two coordinates whose coefficient has opposite sign.
noncomputable def negPairs (f : Cube ι → ℝ) (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact ((Finset.univ \ s).powersetCard 2).filter
    (fun u => fourierCoeff f s * fourierCoeff f (s ∪ u) < 0)

private theorem plain_two (f : Cube ι → ℝ) (s : Finset ι) :
    layer f (fun _ => 1) s 2 =
      ∑ u ∈ (Finset.univ \ s).powersetCard 2, fourierCoeff f (s ∪ u) := by
  classical
  have he : ((Finset.univ \ s).powerset.filter (fun u => u.card = 2)) =
      (Finset.univ \ s).powersetCard 2 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have ho (u : Finset ι) : (∏ _i ∈ u, (1 : ℝ)) = 1 := by simp
  simp only [layer, ho, mul_one, ← Finset.sum_filter, he]

private theorem pair_reindex (v : Finset ι → ℝ) :
    (∑ s : Finset ι, ∑ u ∈ (Finset.univ \ s).powersetCard 2, v (s ∪ u)) =
      ∑ t : Finset ι, (t.card.choose 2 : ℝ) * v t := by
  classical
  have mask (U : Finset (Finset ι)) (g : Finset ι → ℝ) :
      (∑ u ∈ U, g u) = ∑ u : Finset ι, if u ∈ U then g u else 0 := by
    have h : Finset.univ.filter (fun u : Finset ι => u ∈ U) = U := by ext; simp
    rw [← Finset.sum_filter, h]
  have back (s u : Finset ι) (hu : u ⊆ Finset.univ \ s) : (s ∪ u) \ u = s := by
    ext i
    have h : i ∈ u → i ∉ s := fun hi => (Finset.mem_sdiff.mp (hu hi)).2
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have switch (u : Finset ι) :
      (∑ s : Finset ι, if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0) =
      ∑ t : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => s ∪ u) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨fun i hi => Finset.mem_union.mpr (Or.inr hi), hc⟩⟩
    · intro s hs t ht he
      have hs' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).2).1
      have ht' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).2).1
      exact (back s u hs').symm.trans
        ((congrArg (fun k : Finset ι => k \ u) he).trans (back t u ht'))
    · intro t ht
      obtain ⟨hut,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).2
      refine ⟨t \ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨?_,hc⟩⟩, ?_⟩
      · intro i hi
        simp [hi]
      · ext i
        have h : i ∈ u → i ∈ t := fun hi => hut hi
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
    · intro s _
      rfl
  calc
    _ = ∑ s : Finset ι, ∑ u : Finset ι,
          if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0 := by
      exact Finset.sum_congr rfl fun s _ => mask _ _
    _ = ∑ u : Finset ι, ∑ s : Finset ι,
          if u ∈ (Finset.univ \ s).powersetCard 2 then v (s ∪ u) else 0 := Finset.sum_comm
    _ = ∑ u : Finset ι, ∑ t : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 :=
      Finset.sum_congr rfl fun u _ => switch u
    _ = ∑ t : Finset ι, ∑ u : Finset ι, if u ∈ t.powersetCard 2 then v t else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = ∑ _u ∈ t.powersetCard 2, v t := (mask _ (fun _ => v t)).symm
        _ = _ := by simp [Finset.card_powersetCard]

private theorem neg_row (f : Cube ι → ℝ) (s : Finset ι) (z : ℝ) (hz : 0 ≤ z) :
    -(2*z) * (fourierCoeff f s * layer f (fun _ => 1) s 2) ≤
      ((negPairs f s).card : ℝ) * (z * fourierCoeff f s)^2 +
        ∑ u ∈ (Finset.univ \ s).powersetCard 2, (fourierCoeff f (s ∪ u))^2 := by
  classical
  let U := (Finset.univ \ s).powersetCard 2
  let a := fourierCoeff f s
  let b (u : Finset ι) := fourierCoeff f (s ∪ u)
  have point (u : Finset ι) : -(2*z) * (a*b u) ≤
      (if a*b u < 0 then (z*a)^2 else 0) + (b u)^2 := by
    by_cases h : a*b u < 0
    · rw [if_pos h]
      nlinarith only [sq_nonneg (z*a+b u)]
    · rw [if_neg h, zero_add]
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) (le_of_not_gt h)).trans
        (sq_nonneg _)
  have H := Finset.sum_le_sum (s := U) fun u _ => point u
  rw [plain_two]
  change -(2*z)*(a * ∑ u ∈ U, b u) ≤
    ((U.filter (fun u => a*b u < 0)).card : ℝ) * (z*a)^2 + ∑ u ∈ U, (b u)^2
  simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] using H

-- The two costs are the Fourier-square averages of the number of negative
-- extensions above a mask and of the number of pairs below a mask.
theorem branching_budget (f : Cube ι → ℝ) (hf : IsBoolean f) (z : ℝ) (hz : 0 ≤ z) :
    z * ((singletonSum f)^2 - ∑ s : Finset ι, (s.card : ℝ) * (fourierCoeff f s)^2) ≤
      z^2 * (∑ s : Finset ι, ((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) +
        ∑ s : Finset ι, (s.card.choose 2 : ℝ) * (fourierCoeff f s)^2 := by
  classical
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset ι)))
    fun s _ => neg_row f s z hz
  rw [← Finset.mul_sum, Finset.sum_add_distrib, pair_reindex] at H
  have row (s : Finset ι) : ((negPairs f s).card : ℝ) * (z * fourierCoeff f s)^2 =
      z^2 * (((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) := by ring
  simp only [row, ← Finset.mul_sum] at H
  have h : (singletonSum f)^2 +
      2 * (∑ s : Finset ι, fourierCoeff f s * layer f (fun _ => 1) s 2) ≤
      ∑ s : Finset ι, (s.card : ℝ) * (fourierCoeff f s)^2 := by
    simpa [singletonSum] using weighted_nested_bound f hf (fun _ => 1)
  nlinarith only [H, mul_le_mul_of_nonneg_left h hz]

theorem sqrt_degree_of_mean_branching (f : Cube ι → ℝ) (hf : IsBoolean f)
    (B : ℝ) (hB : (∑ s : Finset ι, ((negPairs f s).card : ℝ) * (fourierCoeff f s)^2) ≤ B) :
    singletonSum f ≤ Real.sqrt ((B+2) * (fourierDegree f : ℝ)) := by
  classical
  let d : ℕ := fourierDegree f
  by_cases hd : d = 0
  · have zero (i : ι) : fourierCoeff f {i} = 0 := by
      by_contra hn
      have h : ({i} : Finset ι).card ≤ d := card_bound f _ hn
      simp [hd] at h
    change singletonSum f ≤ Real.sqrt ((B+2) * (d : ℝ))
    simp [singletonSum, zero, hd]
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have I := mean_le_cap f hf (fun s => (s.card : ℝ)) (d : ℝ) (by
    intro s hs
    exact_mod_cast card_bound f s hs)
  have H := mean_le_cap f hf (fun s => (s.card.choose 2 : ℝ)) ((d : ℝ)^2) (by
    intro s hs
    have hc : s.card ≤ d := card_bound f s hs
    have hc' : s.card.choose 2 ≤ d*d := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (by
        first
        | exact Nat.mul_le_mul hc ((Nat.sub_le _ _).trans hc)
        | exact Nat.mul_le_mul ((Nat.sub_le _ _).trans hc) hc)
    simpa only [pow_two] using (show (s.card.choose 2 : ℝ) ≤ (d : ℝ)*d by exact_mod_cast hc'))
  have hb := branching_budget f hf (d : ℝ) hp.le
  have hsq : (singletonSum f)^2 ≤ (B+2) * (d : ℝ) := by
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hp
    nlinarith only [hb, H, mul_le_mul_of_nonneg_left I hp.le,
      mul_le_mul_of_nonneg_left hB (sq_nonneg (d : ℝ))]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))

end BiasJet
```
