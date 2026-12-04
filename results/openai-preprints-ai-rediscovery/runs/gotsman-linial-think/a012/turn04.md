```lean
section
set_option maxHeartbeats 2000000

noncomputable def oeWeight {n : ℕ} (x : Cube n) : ℝ :=
  ∑ i : Fin n, cubeCoord x i

noncomputable def oeMultiplicity {n : ℕ} (A : Finset (Cube n))
    (e : Cube n → Cube n) (z : Cube n) : ℝ := by
  classical
  exact ((A.filter fun x => e x = z).card : ℝ)

private theorem oe_fibers {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (g : Cube n → ℝ) :
    (∑ x ∈ A, g (e x)) = ∑ z, oeMultiplicity A e z * g z := by
  classical
  calc
    _ = ∑ x ∈ A, ∑ z : Cube n, if e x = z then g z else 0 := by simp
    _ = ∑ z : Cube n, ∑ x ∈ A, if e x = z then g z else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter]
      simp [oeMultiplicity, nsmul_eq_mul]

private theorem oe_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

theorem outwardEncodingFlux {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true) :
    averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (∑ x ∈ A, oeWeight (e x)) / (2 : ℝ)^n := by
  classical
  let f (x : Cube n) : ℝ := if x ∈ A then 1 else -1
  let F (i : Fin n) (x : Cube n) : ℝ := if x ∈ A then cubeCoord (e x) i else 0
  have edge (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      2 * ∑ x : Cube n, F i x := by
    let D (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
    have pair (x : Cube n) : D x + D (flipAt i x) ≤ 2 * (F i x + F i (flipAt i x)) := by
      by_cases hx : x ∈ A
      · by_cases hy : flipAt i x ∈ A
        · rcases hinternal x hx i hy with h | h
          · cases h' : e (flipAt i x) i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
          · cases h' : e x i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
        · norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hboundary x hx i hy]
      · by_cases hy : flipAt i x ∈ A
        · have hb := hboundary (flipAt i x) hy i (by simpa only [oe_back] using hx)
          norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hb]
        · norm_num [D, F, f, oe_back, hx, hy]
    let E : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, oe_back i, oe_back i⟩
    have hd : (∑ x, D (flipAt i x)) = ∑ x, D x := E.sum_comp D
    have hf : (∑ x, F i (flipAt i x)) = ∑ x, F i x := E.sum_comp (F i)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, hd, hf] at h
    have hc : (∑ x, D x) = ((sensitiveVertices f i).card : ℝ) := by
      dsimp only [D]
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    linarith only [h, hc]
  have hsum : (∑ i, ∑ x : Cube n, F i x) = ∑ x ∈ A, oeWeight (e x) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : Cube n, if x ∈ A then oeWeight (e x) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [F, hx, oeWeight]
      _ = _ := by rw [← Finset.sum_filter]; simp
  change averageSensitivity f ≤ _
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => edge i)
  simpa only [← Finset.mul_sum, hsum] using he

private theorem oe_partition (t : ℝ) (n : ℕ) :
    (∑ x : Cube n, Real.exp (t * oeWeight x)) = (Real.exp t + Real.exp (-t))^n := by
  classical
  induction n with
  | zero => simp [oeWeight]
  | succ n ih =>
    have step (b : Bool) (x : Cube n) :
        oeWeight (Fin.cons b x) = (if b then 1 else -1) + oeWeight x := by
      simp only [oeWeight, Fin.sum_univ_succ, cubeCoord, Fin.cons_zero, Fin.cons_succ]
    rw [← (blockSplitCube n).sum_comp (fun x : Cube (n+1) => Real.exp (t * oeWeight x)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [blockSplitCube, Equiv.coe_fn_mk, step, Bool.false_eq_true, if_false, if_true,
      mul_add, mul_one, mul_neg, Real.exp_add, ← Finset.mul_sum, ih, pow_succ]
    ring

private theorem oe_entropy_atom (m a : ℝ) (hm : 0 ≤ m) :
    m * a ≤ m * Real.log m - m + Real.exp a := by
  by_cases h : m = 0
  · simpa [h] using (Real.exp_pos a).le
  · have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - Real.log m)) hm
    rw [Real.exp_sub, Real.exp_log hp, div_mul_cancel₀ _ h] at he
    linarith only [he]

theorem outwardEncodingEntropy {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true)
    (t L : ℝ) (ht : 0 ≤ t) :
    t * averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (((∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)) +
        (A.card : ℝ) * (L-1)) / (2 : ℝ)^n +
        Real.exp (-L) * ((Real.exp t + Real.exp (-t))/2)^n) := by
  classical
  let m := oeMultiplicity A e
  have hm (z) : 0 ≤ m z := by
    dsimp [m, oeMultiplicity]
    positivity
  have hmass : (∑ z, m z) = (A.card : ℝ) := by
    simpa [m] using (oe_fibers A e (fun _ => (1 : ℝ))).symm
  have hweight : (∑ z, m z * oeWeight z) = ∑ x ∈ A, oeWeight (e x) :=
    (oe_fibers A e oeWeight).symm
  have hpoint (z : Cube n) :
      t * (m z * oeWeight z) ≤ m z * Real.log (m z) + m z * (L-1) +
        Real.exp (-L) * Real.exp (t * oeWeight z) := by
    have h := oe_entropy_atom (m z) (t * oeWeight z - L) (hm z)
    rw [sub_eq_add_neg, Real.exp_add] at h
    linarith only [h]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hmass, hweight, oe_partition] at H
  apply (mul_le_mul_of_nonneg_left (outwardEncodingFlux A e hboundary hinternal) ht).trans
  rw [div_pow]
  calc
    _ = (2/(2:ℝ)^n) * (t * ∑ x ∈ A, oeWeight (e x)) := by ring
    _ ≤ (2/(2:ℝ)^n) * ((∑ z, m z * Real.log (m z)) + (A.card : ℝ)*(L-1) +
        Real.exp (-L)*(Real.exp t + Real.exp (-t))^n) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by dsimp only [m]; ring

private theorem oe_small_mgf (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ 1/2) :
    (Real.exp t + Real.exp (-t))/2 ≤ Real.exp (2*t^2) := by
  have recip (s : ℝ) (hs : 0 < 1-s) : Real.exp s ≤ 1/(1-s) := by
    apply (le_div_iff₀ hs).2
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    rw [he] at H
    linarith only [H]
  have hp := recip t (by linarith)
  have hm := recip (-t) (by linarith)
  rw [sub_neg_eq_add] at hm
  have ha : 0 < 1-t := by linarith
  have hb : 0 < 1+t := by linarith
  calc
    _ ≤ (1/(1-t) + 1/(1+t))/2 := by linarith only [hp,hm]
    _ ≤ 1+2*t^2 := by
      apply (mul_le_mul_iff_of_pos_right (mul_pos ha hb)).mp
      have he : ((1/(1-t) + 1/(1+t))/2)*((1-t)*(1+t)) = 1 := by
        field_simp [ha.ne', hb.ne'] <;> ring
      rw [he]
      have h₁ : 0 ≤ 1-2*t^2 := by
        nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht), ht]
      nlinarith only [mul_nonneg (sq_nonneg t) h₁]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (2*t^2)]

theorem outwardEncodingEntropySquare {n : ℕ} (hn : 0 < n)
    (A : Finset (Cube n)) (hA : A.Nonempty) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ*((∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)) /
        (2 : ℝ)^n - ρ*Real.log ρ) := by
  classical
  let den := (2 : ℝ)^n
  let ρ := (A.card : ℝ)/den
  let I := averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1)
  let S := ∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)
  change I^2 ≤ 32*(n:ℝ)*ρ*(S/den - ρ*Real.log ρ)
  have hd : 0 < den := by dsimp only [den]; positivity
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hρ : 0 < ρ := div_pos hc hd
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hI₀ : 0 ≤ I := by
    dsimp only [I, averageSensitivity]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hw (x : Cube n) : oeWeight (e x) ≤ (n : ℝ) := calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      cases h : e x i <;> simp [cubeCoord,h]
    _ = _ := by simp
  have hsum : (∑ x ∈ A, oeWeight (e x)) ≤ (A.card : ℝ)*(n : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := A) (fun x _ => hw x))
  have hI₁ : I ≤ 2*ρ*(n : ℝ) := calc
    _ ≤ 2*(∑ x ∈ A, oeWeight (e x))/den := outwardEncodingFlux A e hboundary hinternal
    _ ≤ 2*((A.card : ℝ)*(n : ℝ))/den :=
      div_le_div_of_nonneg_right (by linarith only [hsum]) hd.le
    _ = _ := by dsimp only [ρ]; ring
  let t := I/(8*ρ*(n : ℝ))
  have hdn : 0 < 8*ρ*(n : ℝ) := by positivity
  have ht : 0 ≤ t := div_nonneg hI₀ hdn.le
  have hth : t ≤ 1/2 := (div_le_iff₀ hdn).2 (by
    linarith only [hI₁, mul_nonneg hρ.le hnr.le])
  have htI : t*(8*ρ*(n : ℝ)) = I := div_mul_cancel₀ _ hdn.ne'
  let V := (n : ℝ)*(2*t^2)
  let L := V - Real.log ρ
  have expPow (r : ℝ) (k : ℕ) : (Real.exp r)^k = Real.exp ((k : ℝ)*r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
  have hLV : -L+V = Real.log ρ := by dsimp only [L]; ring
  have htilt : Real.exp (-L)*((Real.exp t + Real.exp (-t))/2)^n ≤ ρ := calc
    _ ≤ Real.exp (-L)*(Real.exp (2*t^2))^n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (oe_small_mgf t ht hth) n) (Real.exp_pos _).le
    _ = Real.exp (-L)*Real.exp V :=
      congrArg (fun y : ℝ => Real.exp (-L)*y) (expPow (2*t^2) n)
    _ = _ := by rw [← Real.exp_add, hLV, Real.exp_log hρ]
  have H := outwardEncodingEntropy A e hboundary hinternal t L ht
  change t*I ≤ 2*((S+(A.card : ℝ)*(L-1))/den +
    Real.exp (-L)*((Real.exp t + Real.exp (-t))/2)^n) at H
  have halg : (S+(A.card : ℝ)*(L-1))/den = S/den + ρ*(L-1) := by
    dsimp only [ρ]
    ring
  rw [halg] at H
  have B : t*I ≤ 2*(S/den + ρ*(L-1) + ρ) := H.trans (by linarith only [htilt])
  have B' : t*I ≤ 2*(S/den-ρ*Real.log ρ) + 4*ρ*(n : ℝ)*t^2 := by
    dsimp only [L,V] at B
    linarith only [B]
  have hmul := mul_le_mul_of_nonneg_right B' (show 0 ≤ 16*ρ*(n : ℝ) by positivity)
  have h₁ : t*(8*ρ*(n : ℝ))*I = I*I := congrArg (fun y : ℝ => y*I) htI
  have h₂ : (t*(8*ρ*(n : ℝ)))^2 = I^2 := congrArg (fun y : ℝ => y^2) htI
  linarith only [hmul, h₁, h₂]

theorem outwardEncodingFiberBound {n : ℕ} (hn : 0 < n)
    (A : Finset (Cube n)) (hA : A.Nonempty) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true)
    {K : ℝ} (hK : 0 < K) (hcap : ∀ z, oeMultiplicity A e z ≤ K) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ^2*Real.log (K/ρ) := by
  classical
  let den := (2 : ℝ)^n
  let ρ := (A.card : ℝ)/den
  let m := oeMultiplicity A e
  have hd : 0 < den := by dsimp only [den]; positivity
  have hρ : 0 < ρ := div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hd
  have hmass : (∑ z, m z) = (A.card : ℝ) := by
    simpa [m] using (oe_fibers A e (fun _ => (1 : ℝ))).symm
  have hpoint (z : Cube n) : m z * Real.log (m z) ≤ m z * Real.log K := by
    by_cases hz : m z = 0
    · simp [hz]
    · have hm : 0 ≤ m z := by dsimp only [m,oeMultiplicity]; positivity
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne hm (Ne.symm hz))
        (hcap z)) hm
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun z _ => hpoint z)
  rw [← Finset.sum_mul, hmass] at H
  have hs := div_le_div_of_nonneg_right H hd.le
  change _ ≤ 32*(n : ℝ)*ρ^2*Real.log (K/ρ)
  calc
    _ ≤ 32*(n : ℝ)*ρ*((∑ z, m z * Real.log (m z))/den - ρ*Real.log ρ) :=
      outwardEncodingEntropySquare hn A hA e hboundary hinternal
    _ ≤ 32*(n : ℝ)*ρ*(((A.card : ℝ)*Real.log K)/den - ρ*Real.log ρ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
    _ = _ := by rw [Real.log_div hK.ne' hρ.ne']; dsimp only [ρ]; ring

-- A witness can change when a bit moves toward its preferred value,
-- provided the new witness has no larger priority. Each output then has
-- at most one preimage per witness, not one per possible witness history.
theorem orderedWitnessEntropyBound {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset (Cube n)) (hA : A.Nonempty) (j : Cube n → ι) (p : ι → Cube n)
    (step : ∀ x ∈ A, ∀ i, x i ≠ p (j x) i →
      flipAt i x ∈ A ∧ j (flipAt i x) ≤ j x) :
    let ρ := (A.card : ℝ) / (2 : ℝ)^n
    (averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1))^2 ≤
      32*(n : ℝ)*ρ^2*Real.log ((Fintype.card ι : ℝ)/ρ) := by
  classical
  let e (x : Cube n) (i : Fin n) := decide (x i = p (j x) i)
  have opposite (a b : Bool) (h : a ≠ b) : (!a) = b := by
    cases a <;> cases b <;> simp_all
  have recover (a b c : Bool) (h : decide (a=c) = decide (b=c)) : a=b := by
    cases a <;> cases b <;> cases c <;> simp_all
  have hb : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true := by
    intro x hx i hy
    by_cases h : x i = p (j x) i
    · simp [e,h]
    · exact (hy (step x hx i h).1).elim
  have hi : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true := by
    intro x hx i hy
    by_cases h : x i = p (j x) i
    · exact Or.inl (by simp [e,h])
    right
    by_contra hn'
    have hne : (flipAt i x) i ≠ p (j (flipAt i x)) i := by
      intro heq
      exact hn' (by simp [e,heq])
    have hle := (step x hx i h).2
    have hge : j x ≤ j (flipAt i x) := by
      simpa only [oe_back] using (step (flipAt i x) hy i hne).2
    apply hne
    rw [le_antisymm hle hge]
    simpa [flipAt] using opposite _ _ h
  have hcap (z : Cube n) : oeMultiplicity A e z ≤ (Fintype.card ι : ℝ) := by
    let T := A.filter fun x => e x = z
    have inj : Function.Injective (fun w : ↥T => j w.val) := by
      intro a b hab
      apply Subtype.ext
      have ha : e a.val = z := (Finset.mem_filter.mp a.property).2
      have hb' : e b.val = z := (Finset.mem_filter.mp b.property).2
      funext i
      have he := congrFun (ha.trans hb'.symm) i
      change decide (a.val i = p (j a.val) i) = decide (b.val i = p (j b.val) i) at he
      change j a.val = j b.val at hab
      rw [hab] at he
      exact recover _ _ _ he
    have hcard : T.card ≤ Fintype.card ι := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj
    change (T.card : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hcard
  letI : Nonempty ι := ⟨j (fun _ => false)⟩
  have hpos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  exact outwardEncodingFiberBound hn A hA e hb hi hpos hcap

end
```
