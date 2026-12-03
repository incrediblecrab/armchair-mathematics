```lean
theorem thinning_local_pair_budget {L : Type*} [DecidableEq L]
    (I U V : Finset L) (q : ℝ) (p r j : L → ℝ)
    (hUI : U ⊆ I) (hq : 0 < q)
    (hj : ∀ i ∈ I, 0 ≤ j i)
    (hshared : ∀ i ∈ U ∩ V, j i * q ≤ p i * r i)
    (hother : ∀ i ∈ I, i ∉ U ∩ V → j i ≤ p i * r i) :
    (∏ i ∈ I, j i) ≤ ((∏ i ∈ I, p i) * ∏ i ∈ I, r i) / q^(U ∩ V).card := by
  classical
  have hsub : U ∩ V ⊆ I := fun i hi => hUI (Finset.mem_inter.mp hi).1
  let c := fun i : L => if i ∈ U ∩ V then q else 1
  have hprod : ∏ i ∈ I, c i = q^(U ∩ V).card := by
    rw [← Finset.prod_sdiff hsub]
    have h₁ : ∏ i ∈ I \ (U ∩ V), c i = 1 := Finset.prod_eq_one
      (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
    have h₂ : (∏ i ∈ U ∩ V, c i) = ∏ _i ∈ U ∩ V, q := by
      exact Finset.prod_congr rfl (fun i hi => if_pos hi)
    simp [h₁, h₂]
  rw [le_div_iff₀ (pow_pos hq _), ← hprod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    exact mul_nonneg (hj i hi) (by dsimp [c]; split <;> positivity)
  · intro i hi
    by_cases h : i ∈ U ∩ V
    · simpa only [c, if_pos h] using hshared i h
    · simpa only [c, if_neg h, mul_one] using hother i hi h

theorem thinning_overlap_charge_obstruction {E : Type*} (Z : Finset E)
    (t : E → ℕ) {q p m D s g e : ℝ}
    (hD : 0 < D) (hg : m/2 ≤ g)
    (hp : p = 1/(4*D)) (hs : q*s ≤ m/(32*D)) (he : e ≤ m*D/2)
    (hexchange : g*p ≤ q*s + (e + ∑ a ∈ Z, 1/q^(t a))*p^2) :
    m*D ≤ ∑ a ∈ Z, 1/q^(t a) := by
  subst p
  let z := ∑ a ∈ Z, 1/q^(t a)
  change m*D ≤ z
  change g*(1/(4*D)) ≤ q*s + (e+z)*(1/(4*D))^2 at hexchange
  have hbudget : (m/2)*(1/(4*D)) ≤ m/(32*D) + (m*D/2+z)*(1/(4*D))^2 :=
    (mul_le_mul_of_nonneg_right hg (by positivity)).trans (hexchange.trans
      (add_le_add hs (mul_le_mul_of_nonneg_right (add_le_add he (le_refl z)) (sq_nonneg _))))
  have hid : (m/(32*D) + (m*D/2+z)*(1/(4*D))^2) - (m/2)*(1/(4*D)) =
      (z-m*D)/(16*D^2) := by field_simp <;> ring
  have h : (0 : ℝ) / (16*D^2) ≤ (z-m*D)/(16*D^2) := by
    rw [zero_div]
    linarith only [hbudget, hid]
  have := (div_le_div_iff_of_pos_right (show 0 < 16*D^2 by positivity)).mp h
  linarith

-- Orient each unclashed overlapping edge (x,y) at a light endpoint x,
-- and tag it with a shared light blocker s. For c=(x,s), Y(c) is the
-- common neighborhood. Each neighbor y consumes at most one slot in c.
theorem thinning_light_slot_charge {V : Type*} [DecidableEq V]
    (Z C : Finset (V × V)) (tag : V × V → V) (Y : V × V → Finset V)
    (t : V × V → ℕ) (k : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hc : ∀ e ∈ Z, (e.1, tag e) ∈ C)
    (hy : ∀ e ∈ Z, e.2 ∈ Y (e.1, tag e))
    (ht : ∀ e ∈ Z, t e ≤ k) :
    (∑ e ∈ Z, 1 / q^(t e)) ≤ (∑ c ∈ C, ((Y c).card : ℝ)) / q^k := by
  classical
  let slot : V × V → V × V := fun e => (e.1, tag e)
  have hcard (c : V × V) :
      (Z.filter (fun e => slot e = c)).card ≤ (Y c).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨heZ, hec⟩ := Finset.mem_filter.mp he
      exact hec ▸ hy e heZ
    · intro e he f hf hef
      have h := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
      exact Prod.ext (congrArg Prod.fst h) hef
  calc
    _ = ∑ c ∈ C, ∑ e ∈ Z with slot e = c, 1 / q^(t e) :=
      (Finset.sum_fiberwise_of_maps_to (g := slot) hc _).symm
    _ ≤ ∑ c ∈ C, ((Y c).card : ℝ) / q^k := by
      apply Finset.sum_le_sum
      intro c _
      calc
        _ ≤ ∑ _e ∈ Z.filter (fun e => slot e = c), 1 / q^k := by
          apply Finset.sum_le_sum
          intro e he
          exact one_div_le_one_div_of_le (pow_pos hq _) (pow_le_pow_of_le_one
            hq.le hq' (ht e (Finset.mem_filter.mp he).1))
        _ = ((Z.filter (fun e => slot e = c)).card : ℝ) / q^k := by
          simp [div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard c) (pow_pos hq _).le
    _ = _ := by rw [Finset.sum_div]
```
