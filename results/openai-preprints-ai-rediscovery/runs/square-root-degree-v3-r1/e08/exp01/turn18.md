```lean
namespace GraphGate

variable {ι : Type*}

private def flip (z b : Bool) : Bool := if z then !b else b

private def enc : Bool × Cube ι ≃ Cube (Option ι) where
  toFun := fun ⟨z, x⟩ j =>
    match j with
    | none => z
    | some i => flip z (x i)
  invFun := fun y => (y none, fun i => flip (y none) (y (some i)))
  left_inv := by
    rintro ⟨z, x⟩
    cases z <;> simp [flip]
  right_inv := by
    intro y
    funext j
    cases j with
    | none => rfl
    | some i => cases h : y none <;> simp [flip, h]

private def emb : ι ↪ Option ι where
  toFun := some
  inj' := by intro i j h; simpa using h

private theorem not_mem_map (t : Finset ι) :
    none ∉ t.map emb := by
  simp [Finset.mem_map, emb]

private noncomputable def mask (b : Bool) (t : Finset ι) : Finset (Option ι) := by
  classical
  exact if b then insert none (t.map emb) else t.map emb

noncomputable def gate (f : Cube ι → ℝ) (y : Cube (Option ι)) : ℝ :=
  sign (y none) * f (fun i => flip (y none) (y (some i)))

theorem boolean {f : Cube ι → ℝ} (hf : IsBoolean f) : IsBoolean (gate f) := by
  intro y
  rcases hf (fun i => flip (y none) (y (some i))) with h | h <;>
    unfold gate <;> rw [h] <;> cases hy : y none <;> norm_num [sign]

private theorem gate_enc (f : Cube ι → ℝ) (z : Bool) (x : Cube ι) :
    gate f (enc (z, x)) = sign z * f x := by
  cases z <;> simp [gate, enc, flip]

private theorem sign_flip (z b : Bool) : sign (flip z b) = sign z * sign b := by
  cases z <;> cases b <;> norm_num [flip, sign]

private theorem char_enc (b z : Bool) (t : Finset ι) (x : Cube ι) :
    character (mask b t) (enc (z,x)) =
      (if b then sign z else 1) * (sign z ^ t.card * character t x) := by
  classical
  have hc : character (t.map emb) (enc (z,x)) = sign z ^ t.card * character t x := by
    unfold character
    rw [Finset.prod_map]
    change (∏ i ∈ t, sign (flip z (x i))) = _
    simp only [sign_flip, Finset.prod_mul_distrib, Finset.prod_const]
  cases b with
  | false => simpa [mask] using hc
  | true =>
    change character (insert none (t.map emb)) (enc (z,x)) = sign z * _
    unfold character
    rw [Finset.prod_insert (not_mem_map t)]
    exact congrArg (sign z * ·) hc

variable [Fintype ι]

private theorem split_avg (F : Cube (Option ι) → ℝ) :
    average F =
      (average (fun x => F (enc (false,x))) + average (fun x => F (enc (true,x)))) / 2 := by
  classical
  have hc : (Fintype.card (Cube (Option ι)) : ℝ) = 2 * (Fintype.card (Cube ι) : ℝ) := by
    rw [← Fintype.card_congr (enc (ι := ι)), Fintype.card_prod]
    simp
  unfold average
  rw [hc, ← (enc (ι := ι)).sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, mul_inv_rev]
  ring

private theorem coeff (f : Cube ι → ℝ) (b : Bool) (t : Finset ι) :
    fourierCoeff (gate f) (mask b t) =
      ((1 + (if b then (1 : ℝ) else -1) * (-1)^t.card) / 2) * fourierCoeff f t := by
  classical
  have H (z : Bool) :
      average (fun x => gate f (enc (z,x)) * character (mask b t) (enc (z,x))) =
        (sign z * (if b then sign z else 1) * sign z ^ t.card) * fourierCoeff f t := by
    have hx (x : Cube ι) :
        gate f (enc (z,x)) * character (mask b t) (enc (z,x)) =
          (sign z * (if b then sign z else 1) * sign z ^ t.card) *
            (f x * character t x) := by
      rw [gate_enc, char_enc]
      ring
    simp only [hx, average, fourierCoeff, ← Finset.mul_sum]
    ring
  change average (fun x => gate f x * character (mask b t) x) = _
  rw [split_avg, H false, H true]
  cases b <;> simp [sign] <;> ring

theorem balanced (f : Cube ι → ℝ) : fourierCoeff (gate f) ∅ = 0 := by
  simpa [mask] using coeff f false ∅

theorem gain (f : Cube ι → ℝ) :
    singletonSum (gate f) = average f + singletonSum f := by
  classical
  have h₀ : fourierCoeff (gate f) {none} = average f := by
    have H := coeff f true ∅
    norm_num [mask, fourierCoeff, character] at H ⊢
    exact H
  have h₁ (i : ι) : fourierCoeff (gate f) {some i} = fourierCoeff f {i} := by
    have H := coeff f false {i}
    norm_num [mask, emb] at H
    exact H
  simp [singletonSum, Fintype.sum_option, h₀, h₁, add_comm]

private theorem mask_cases (s : Finset (Option ι)) : ∃ b t, s = mask b t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨false, ∅, by simp [mask]⟩
  | @insert a s _ ih =>
    obtain ⟨b,t,rfl⟩ := ih
    cases a with
    | none =>
      refine ⟨true,t,?_⟩
      cases b <;> simp [mask]
    | some i =>
      refine ⟨b,insert i t,?_⟩
      cases b <;> simp [mask, emb, Finset.insert_comm]

theorem degree_le (f : Cube ι → ℝ) (D : ℕ) (hD : Odd D) (hf : fourierDegree f ≤ D) :
    fourierDegree (gate f) ≤ D := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  obtain ⟨b,t,rfl⟩ := mask_cases s
  have h := (Finset.mem_filter.mp hs).2
  rw [coeff] at h
  have ht : fourierCoeff f t ≠ 0 := (mul_ne_zero_iff.mp h).2
  have hc : t.card ≤ fourierDegree f := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hd := hc.trans hf
  cases b with
  | false => simpa [mask] using hd
  | true =>
    have hne : t.card ≠ D := by
      intro he
      apply h
      simp [he, hD.neg_one_pow]
    have hlt : t.card + 1 ≤ D := by omega
    simpa [mask, not_mem_map] using hlt

end GraphGate
```
