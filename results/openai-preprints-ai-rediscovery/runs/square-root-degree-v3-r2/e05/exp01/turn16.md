```lean
private def packLift {ι : Type*} [DecidableEq ι] (z : ι) (t : Finset ι) : Finset ι :=
  if Even t.card then insert z t else t

private theorem pack_sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem pack_sign_pow (b : Bool) (k : ℕ) :
    sign b ^ k = if Even k then 1 else sign b := by
  rcases Nat.even_or_odd k with ⟨j,h⟩ | ⟨j,h⟩
  · have he : Even k := ⟨j,h⟩
    rw [if_pos he,h,pow_add]
    simpa only [← mul_pow, pack_sign_sq, one_pow]
  · have ho : Odd k := ⟨j,h⟩
    rw [if_neg ho.not_even,h,pow_succ,pow_mul]
    simp [pow_two, pack_sign_sq]

private theorem pack_lift_char {ι : Type*} [DecidableEq ι] (z : ι)
    (t : Finset ι) (hz : z ∉ t) (x : Cube ι) :
    sign (x z) * (sign (x z) ^ t.card * character t x) =
      character (packLift z t) x := by
  rw [pack_sign_pow]
  by_cases h : Even t.card
  · simp [packLift,h,ch_ins hz]
  · simp [packLift,h,← mul_assoc,pack_sign_sq]

private def packHit {ι : Type*} (s : Finset ι) (mask : Cube ι) (z : ι)
    (x : Cube ι) : Prop :=
  ∀ i ∈ s, sign (mask i) * (sign (x z) * sign (x i)) = 1

private noncomputable def packTerm {ι : Type*} (s : Finset ι) (mask : Cube ι)
    (z : ι) (x : Cube ι) : ℝ := by
  classical
  exact if packHit s mask z x then sign (x z) else 0

private theorem pack_expand {ι : Type*} [DecidableEq ι] (z : ι) (s : Finset ι)
    (hz : z ∉ s) (mask x : Cube ι) :
    packTerm s mask z x =
      (2 : ℝ)⁻¹ ^ s.card * ∑ t ∈ s.powerset,
        character t mask * character (packLift z t) x := by
  classical
  let L (i : ι) := sign (mask i) * (sign (x z) * sign (x i))
  have hl (i : ι) : L i = 1 ∨ L i = -1 := by
    cases a : mask i <;> cases b : x z <;> cases c : x i <;>
      norm_num [L,sign,a,b,c]
  have hprod : ∏ i ∈ s, (1 + L i) =
      if packHit s mask z x then (2 : ℝ)^s.card else 0 := by
    by_cases h : packHit s mask z x
    · rw [if_pos h]
      calc
        _ = ∏ _i ∈ s, (2 : ℝ) := Finset.prod_congr rfl fun i hi => by
          change 1 + L i = 2
          rw [show L i = 1 from h i hi]; norm_num
        _ = _ := by simp
    · rw [if_neg h]
      unfold packHit at h
      push_neg at h
      obtain ⟨i,hi,hh⟩ := h
      exact Finset.prod_eq_zero hi (by rw [(hl i).resolve_left hh]; norm_num)
  have he (t : Finset ι) (ht : t ∈ s.powerset) :
      sign (x z) * (∏ i ∈ t, L i) = character t mask * character (packLift z t) x := by
    have hzt : z ∉ t := fun hm => hz (Finset.mem_powerset.mp ht hm)
    rw [← pack_lift_char z t hzt x]
    simp only [L,Finset.prod_mul_distrib,Finset.prod_const,character]
    ring
  have hex : ∏ i ∈ s, (1 + L i) = ∑ t ∈ s.powerset, ∏ i ∈ t, L i := by
    first | exact Finset.prod_one_add _ _ | exact?
  rw [← Finset.sum_congr rfl he, ← Finset.mul_sum, ← hex, hprod]
  by_cases h : packHit s mask z x <;> simp [packTerm,h,← mul_assoc,inv_pow] <;> ring_nf
```
