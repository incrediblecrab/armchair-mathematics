```lean
namespace LoweringGram

private def flip {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ s then s.erase i else insert i s

private theorem flip_hit {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    i ∈ flip i s ↔ i ∉ s := by
  by_cases h : i ∈ s <;> simp [flip,h]

private theorem flip_away {n : ℕ} {j i : Fin n} (h : j ≠ i) (s : Finset (Fin n)) :
    j ∈ flip i s ↔ j ∈ s := by
  by_cases hi : i ∈ s <;> simp [flip,hi,h]

private theorem flip_inv {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    flip i (flip i s) = s := by
  ext j
  by_cases h : j = i
  · subst j; simp only [flip_hit,not_not]
  · simp only [flip_away h]

private theorem flip_comm {n : ℕ} (i j : Fin n) (s : Finset (Fin n)) :
    flip i (flip j s) = flip j (flip i s) := by
  by_cases hij : i = j
  · subst j; rfl
  ext k
  by_cases hi : k = i
  · subst k; simp only [flip_hit,flip_away hij]
  by_cases hj : k = j
  · subst k; simp only [flip_hit,flip_away (Ne.symm hij)]
  · simp only [flip_away hi,flip_away hj]

private def flipPerm {n : ℕ} (i : Fin n) : Finset (Fin n) ≃ Finset (Fin n) :=
  ⟨flip i, flip i, flip_inv i, flip_inv i⟩

private theorem reconstruct {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    parityChartProj Finset.univ f x = f x := by
  classical
  let c : ℝ := Fintype.card (Cube (Fin n))
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have kernel (y : Cube (Fin n)) :
      (∑ s : Finset (Fin n), character s y * character s x) =
        if y = x then c else 0 := by
    have hp : (∑ s : Finset (Fin n), character s y * character s x) =
        ∏ i : Fin n, (1 + sign (y i) * sign (x i)) := by
      rw [Finset.prod_one_add]
      simp [character,Finset.prod_mul_distrib]
    rw [hp]
    by_cases h : y = x
    · subst y
      norm_num [pack_sign_sq,c,Cube]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i :=
        not_forall.mp (fun hh => h (funext hh))
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = ∑ s : Finset (Fin n), average (fun y => f y * (character s y * character s x)) := by
      unfold parityChartProj
      apply Finset.sum_congr rfl
      intro s _
      rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
      simp only [average,mul_assoc,Finset.sum_mul]
    _ = average (fun y => ∑ s : Finset (Fin n), f y * (character s y * character s x)) :=
      (cut_avg_sum Finset.univ (fun s y => f y * (character s y * character s x))).symm
    _ = f x := by
      simp_rw [← Finset.mul_sum,kernel]
      change c⁻¹ * (∑ y, f y * (if y = x then c else 0)) = f x
      have hs : (∑ y, f y * (if y = x then c else 0)) = f x * c := by simp [mul_ite]
      rw [hs]
      field_simp [hc] <;> ring

private theorem inner {n : ℕ} (f g : Cube (Fin n) → ℝ) :
    average (fun x => f x * g x) =
      ∑ s : Finset (Fin n), fourierCoeff f s * fourierCoeff g s := by
  simpa only [reconstruct] using parityChart_inner Finset.univ f g

private theorem bit_coeff {n : ℕ} (f : Cube (Fin n) → ℝ) (i : Fin n)
    (s : Finset (Fin n)) :
    fourierCoeff (fun x => sign (x i) * f x) s = fourierCoeff f (flip i s) := by
  classical
  have pt (x : Cube (Fin n)) :
      sign (x i) * character s x = character (flip i s) x := by
    by_cases hi : i ∈ s
    · rw [flip,if_pos hi,ch_split hi x,← mul_assoc,pack_sign_sq,one_mul]
    · rw [flip,if_neg hi,ch_ins hi x]
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  apply congrArg average
  funext x
  rw [← pt]
  ring

private theorem bit_orth {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (i j : Fin n) :
    (∑ s : Finset (Fin n), fourierCoeff f (flip i s) * fourierCoeff f (flip j s)) =
      if i = j then 1 else 0 := by
  let b (k : Fin n) (x : Cube (Fin n)) := sign (x k) * f x
  have hb (k : Fin n) (s : Finset (Fin n)) :
      fourierCoeff (b k) s = fourierCoeff f (flip k s) := bit_coeff f k s
  have hh := (inner (b i) (b j)).symm
  simp_rw [hb] at hh
  have pt (x : Cube (Fin n)) : b i x * b j x = character {i} x * character {j} x := by
    simp only [b,character,Finset.prod_singleton]
    rcases hf x with h | h <;> rw [h] <;> ring
  calc
    _ = average (fun x => b i x * b j x) := hh
    _ = average (fun x => character {i} x * character {j} x) := congrArg average (funext pt)
    _ = _ := by simpa using cut_orth ({i} : Finset (Fin n)) {j}

private def down {n : ℕ} (a : Finset (Fin n) → ℝ) (i : Fin n)
    (s : Finset (Fin n)) : ℝ := if i ∈ s then 0 else a (flip i s)

private def up {n : ℕ} (a : Finset (Fin n) → ℝ) (i : Fin n)
    (s : Finset (Fin n)) : ℝ := if i ∈ s then a (flip i s) else 0

noncomputable def lowerSum {n : ℕ} (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (s : Finset (Fin n)) : ℝ := ∑ i, w i * down a i s

noncomputable def upperSum {n : ℕ} (a : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (s : Finset (Fin n)) : ℝ := ∑ i, w i * up a i s

private theorem half_row {n : ℕ} (a : Finset (Fin n) → ℝ) (i j : Fin n)
    (hz : i ≠ j → (∑ s, a (flip i s) * a (flip j s)) = 0) :
    (∑ s, down a i s * a (flip j s)) =
      if i = j then (∑ s, if i ∈ s then (a s)^2 else 0) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    let V (s : Finset (Fin n)) := if i ∈ s then (a s)^2 else 0
    have pt (s : Finset (Fin n)) : down a i s * a (flip i s) = V (flipPerm i s) := by
      change down a i s * a (flip i s) = if i ∈ flip i s then (a (flip i s))^2 else 0
      by_cases h : i ∈ s <;> simp [down,flip_hit,h,pow_two]
    simp_rw [pt]
    exact (flipPerm i).sum_comp V
  · rw [if_neg hij]
    let e := (flipPerm i).trans (flipPerm j)
    let V (s : Finset (Fin n)) := down a i s * a (flip j s)
    have he (s : Finset (Fin n)) : e s = flip j (flip i s) := rfl
    have h₁ (s : Finset (Fin n)) : flip i (e s) = flip j s := by
      rw [he,flip_comm i j (flip i s),flip_inv]
    have h₂ (s : Finset (Fin n)) : flip j (e s) = flip i s := by rw [he,flip_inv]
    have hm (s : Finset (Fin n)) : i ∈ e s ↔ i ∉ s := by rw [he,flip_away hij,flip_hit]
    have pt (s : Finset (Fin n)) : V s + V (e s) = a (flip i s) * a (flip j s) := by
      dsimp only [V,down]
      simp only [hm,h₁,h₂]
      by_cases h : i ∈ s <;> simp [h,mul_comm]
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => pt s)
    rw [Finset.sum_add_distrib,e.sum_comp V,hz hij] at H
    change (∑ s, V s) = 0
    linarith only [H]

/-- Booleanity makes the full flip rows orthonormal. Pairing masks by
flipping both indices makes their off-diagonal inner products vanish even
after restricting the first row to its lowering half. -/
theorem weighted_gram {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) :
    let a := fourierCoeff f
    (∑ s, (lowerSum a w s)^2) + (∑ s, lowerSum a w s * upperSum a w s) =
      ∑ s, (∑ i ∈ s, (w i)^2) * (a s)^2 := by
  classical
  let a := fourierCoeff f
  let l := lowerSum a w
  let u := upperSum a w
  have row (i j : Fin n) :
      (∑ s, down a i s * a (flip j s)) =
        if i = j then (∑ s, if i ∈ s then (a s)^2 else 0) else 0 :=
    half_row a i j (fun h => by simpa only [a,if_neg h] using bit_orth f hf i j)
  have both (s : Finset (Fin n)) : l s + u s = ∑ j, w j * a (flip j s) := by
    dsimp only [l,u,lowerSum,upperSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ∈ s <;> simp [down,up,h]
  have expand (s : Finset (Fin n)) : l s * (l s + u s) =
      ∑ i, ∑ j, (w i * w j) * (down a i s * a (flip j s)) := by
    rw [both]
    dsimp only [l,lowerSum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∑ s, (l s)^2) + (∑ s, l s * u s) = _
  calc
    _ = ∑ s, l s * (l s + u s) := by simp only [mul_add,pow_two,Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, ∑ s, (w i * w j) * (down a i s * a (flip j s)) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, (w i)^2 * (∑ s, if i ∈ s then (a s)^2 else 0) := by
      simp only [← Finset.mul_sum,row]
      simp [mul_ite,pow_two]
    _ = ∑ i, ∑ s, if i ∈ s then (w i)^2 * (a s)^2 else 0 := by
      simp [Finset.mul_sum,mul_ite]
    _ = ∑ s, ∑ i, if i ∈ s then (w i)^2 * (a s)^2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have hF : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
      rw [← Finset.sum_filter,hF,Finset.sum_mul]

theorem weighted_degree_certificate {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (K : ℝ)
    (hcap : ∀ s, fourierCoeff f s ≠ 0 → ∑ i ∈ s, (w i)^2 ≤ K) :
    let a := fourierCoeff f
    (∑ i, w i * a {i})^2 + (∑ s, lowerSum a w s * upperSum a w s) ≤ K := by
  classical
  let a := fourierCoeff f
  have hff (x : Cube (Fin n)) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have hn : (∑ s, (a s)^2) = 1 := by
    simpa only [a,pow_two,hff,show average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 by
      simp [average]] using (inner f f).symm
  have hlo : (∑ i, w i * a {i})^2 ≤ ∑ s, (lowerSum a w s)^2 := by
    calc
      _ = (lowerSum a w ∅)^2 := by simp [lowerSum,down,flip]
      _ ≤ _ := Finset.single_le_sum (fun s _ => sq_nonneg (lowerSum a w s))
        (Finset.mem_univ ∅)
  calc
    _ ≤ (∑ s, (lowerSum a w s)^2) + ∑ s, lowerSum a w s * upperSum a w s :=
      add_le_add_right hlo _
    _ = ∑ s, (∑ i ∈ s, (w i)^2) * (a s)^2 := weighted_gram f hf w
    _ ≤ ∑ s, K * (a s)^2 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : a s = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (hcap s h) (sq_nonneg _)
    _ = K := by rw [← Finset.mul_sum,hn,mul_one]

/-- The square-root bound holds when Fourier coefficients on comparable
masks at distance two never have opposite signs. This condition is on
individual inclusions, and does not require missing Fourier levels. -/
theorem sqrt_of_inclusions {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (h : ∀ (s : Finset (Fin n)) (i j : Fin n), i ∉ s → j ∈ s →
      0 ≤ fourierCoeff f (insert i s) * fourierCoeff f (s.erase j)) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  let a := fourierCoeff f
  let w := fun _ : Fin n => (1 : ℝ)
  have hcross : 0 ≤ ∑ s, lowerSum a w s * upperSum a w s := by
    apply Finset.sum_nonneg
    intro s _
    unfold lowerSum upperSum
    rw [Finset.sum_mul]
    apply Finset.sum_nonneg
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_nonneg
    intro j _
    by_cases hi : i ∈ s
    · simp [down,hi]
    by_cases hj : j ∈ s
    · simpa [a,w,down,up,flip,hi,hj] using h s i j hi hj
    · simp [up,hj]
  have hh := weighted_degree_certificate f hf w (fourierDegree f) (by
    intro s hs
    have hd : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
    simpa [w] using (show (s.card : ℝ) ≤ fourierDegree f by exact_mod_cast hd))
  change (∑ i, w i * a {i})^2 + (∑ s, lowerSum a w s * upperSum a w s) ≤ _ at hh
  have e : (∑ i, w i * a {i}) = singletonSum f := by simp [w,a,singletonSum]
  rw [e] at hh
  have hsq : (singletonSum f)^2 ≤ (fourierDegree f : ℝ) := by linarith only [hh,hcross]
  calc
    _ ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

end LoweringGram
```
