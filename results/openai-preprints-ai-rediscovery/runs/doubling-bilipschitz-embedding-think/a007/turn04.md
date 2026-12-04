```lean
private def cubeMiss {I : Type*} [DecidableEq I] (A T U : Finset I) : Finset I :=
  A.filter (fun i => ¬ (i ∈ T ↔ i ∈ U))

private def cubeWeight {I : Type*} [DecidableEq I] (A T U : Finset I) : ℝ :=
  (1/8 : ℝ) ^ (cubeMiss A T U).card

-- Choose a vertex whose total agreement weight with the given centers
-- is no larger than the mean, without enumerating the cube.
private theorem cube_avoid {I Y : Type*} [DecidableEq I]
    (A : Finset I) (C : Finset Y) (tag : Y → Finset I) :
    ∃ T : Finset I, T ⊆ A ∧
      (∑ c ∈ C, cubeWeight A T (tag c)) ≤ (9/16 : ℝ)^A.card * C.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp [cubeWeight, cubeMiss]⟩
  | @insert a A ha ih =>
    obtain ⟨T,hT,score⟩ := ih
    have hat : a ∉ T := fun h => ha (hT h)
    have ins (W U : Finset I) :
        cubeWeight (insert a A) W U =
          (if (a ∈ W ↔ a ∈ U) then (1 : ℝ) else 1/8) * cubeWeight A W U := by
      have hn : a ∉ cubeMiss A W U := fun h => ha (Finset.mem_filter.mp h).1
      have e : cubeMiss (insert a A) W U =
          (if ¬ (a ∈ W ↔ a ∈ U) then insert a (cubeMiss A W U) else cubeMiss A W U) := by
        simp only [cubeMiss, Finset.filter_insert]
      unfold cubeWeight
      rw [e]
      by_cases h : a ∈ W ↔ a ∈ U <;> simp [h,hn,pow_succ,mul_comm]
    have keep (U : Finset I) : cubeWeight A (insert a T) U = cubeWeight A T U := by
      have e : cubeMiss A (insert a T) U = cubeMiss A T U := by
        ext i
        by_cases h : i = a
        · subst i
          simp [cubeMiss,ha]
        · simp [cubeMiss,h]
      simp only [cubeWeight,e]
    have pair (c : Y) :
        cubeWeight (insert a A) T (tag c) + cubeWeight (insert a A) (insert a T) (tag c) =
          (9/8 : ℝ) * cubeWeight A T (tag c) := by
      by_cases h : a ∈ tag c <;> simp [ins,keep,h,hat] <;> ring
    have both :
        (∑ c ∈ C, cubeWeight (insert a A) T (tag c)) +
        (∑ c ∈ C, cubeWeight (insert a A) (insert a T) (tag c)) =
        (9/8 : ℝ) * ∑ c ∈ C, cubeWeight A T (tag c) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => pair c)
    have bound := mul_le_mul_of_nonneg_left score (by norm_num : (0 : ℝ) ≤ 9/8)
    have step : (9/16 : ℝ)^(insert a A).card * C.card =
        (9/16 : ℝ) * ((9/16 : ℝ)^A.card * C.card) := by
      simp [ha,pow_succ] <;> ring
    rw [step]
    by_cases h : (∑ c ∈ C, cubeWeight (insert a A) T (tag c)) ≤
        (9/16 : ℝ) * ((9/16 : ℝ)^A.card * C.card)
    · exact ⟨T, fun i hi => Finset.mem_insert.mpr (Or.inr (hT hi)), h⟩
    · refine ⟨insert a T, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with e | e
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert.mpr (Or.inr (hT e))
      · linarith only [h,both,bound]

private theorem cube_doubling_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {I : Type*} [DecidableEq I] (A : Finset I) (q : ℝ) (hq : 0 < q)
    (p : Finset I → S)
    (rad : ∀ T ⊆ A, dist (p T) (p ∅)^2 ≤ (A.card : ℝ)*q^2)
    (sep : ∀ T ⊆ A, ∀ U ⊆ A,
      ((cubeMiss A T U).card : ℝ)*q^2 ≤ (128 : ℝ)^2 * dist (p T) (p U)^2) :
    2^A.card ≤ b^22 := by
  classical
  by_cases hz : A.card = 0
  · obtain ⟨C,hC,cover⟩ := hb (p ∅) 1 (by norm_num)
    obtain ⟨c,hc,_⟩ := cover (p ∅) (by simp)
    have hbpos : 0 < b := lt_of_lt_of_le (Finset.card_pos.mpr ⟨c,hc⟩) hC
    rw [hz,pow_zero]
    exact (show 0 < b^22 by positivity)
  have hmpos : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  let R := Real.sqrt (A.card : ℝ) * q
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRsq : R^2 = (A.card : ℝ)*q^2 := by
    rw [show R = Real.sqrt (A.card : ℝ) * q from rfl, mul_pow, Real.sq_sqrt hmpos.le]
  let r := R / 1024
  have hr : 0 < r := by dsimp only [r]; positivity
  have inside (T : Finset I) (hT : T ⊆ A) : dist (p T) (p ∅) < (2 : ℝ)^11*r := by
    have H := rad T hT
    have L : dist (p T) (p ∅) ≤ R := by
      by_contra! h
      have pos := mul_pos (sub_pos.mpr h)
        (show 0 < dist (p T) (p ∅) + R by linarith only [h,hR])
      nlinarith only [H,hRsq,pos]
    dsimp only [r]
    linarith only [L,hR]
  obtain ⟨C,hC,cover⟩ := partition_doubling_cover S b hb (p ∅) r hr 11
  have reps (c : S) : ∃ U : Finset I,
      (∃ T : Finset I, T ⊆ A ∧ dist (p T) c < r) → U ⊆ A ∧ dist (p U) c < r := by
    by_cases h : ∃ T : Finset I, T ⊆ A ∧ dist (p T) c < r
    · obtain ⟨T,hT,ht⟩ := h
      exact ⟨T,fun _ => ⟨hT,ht⟩⟩
    · exact ⟨∅,fun he => (h he).elim⟩
  choose tag htag using reps
  obtain ⟨T,hT,score⟩ := cube_avoid A C tag
  obtain ⟨c,hc,hnear⟩ := cover (p T) (inside T hT)
  obtain ⟨hU,hUc⟩ := htag c ⟨T,hT,hnear⟩
  have D : dist (p T) (p (tag c)) < R/512 := by
    have H := dist_triangle (p T) c (p (tag c))
    rw [dist_comm c (p (tag c))] at H
    dsimp only [r] at hnear hUc
    linarith only [H,hnear,hUc]
  let m := (cubeMiss A T (tag c)).card
  have HS : (m : ℝ)*q^2 ≤ (128 : ℝ)^2 * dist (p T) (p (tag c))^2 :=
    sep T hT (tag c) hU
  have D2 := pow_le_pow_left₀ dist_nonneg D.le 2
  have h16 : 16*m ≤ A.card := by
    have H : (16 : ℝ)*m ≤ (A.card : ℝ) := by
      by_contra! hn
      have bad := mul_pos (sub_pos.mpr hn) (show 0 < q^2 by positivity)
      nlinarith only [HS,D2,hRsq,bad]
    exact_mod_cast H
  have low : (7/8 : ℝ)^A.card ≤ cubeWeight A T (tag c) := by
    change (7/8 : ℝ)^A.card ≤ (1/8 : ℝ)^m
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h16
    rw [hk,pow_add,pow_mul]
    have remBound (i : ℕ) : (7/8 : ℝ)^i ≤ 1 := by
      induction i with
      | zero => norm_num
      | succ i ih => rw [pow_succ]; linarith only [ih]
    calc
      _ ≤ ((7/8 : ℝ)^16)^m * 1 :=
        mul_le_mul_of_nonneg_left (remBound k) (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have single : cubeWeight A T (tag c) ≤ ∑ z ∈ C, cubeWeight A T (tag z) :=
    Finset.single_le_sum (fun z _ => by unfold cubeWeight; positivity) hc
  have H := low.trans (single.trans score)
  have key : (7/8 : ℝ)^A.card = (14/9 : ℝ)^A.card * (9/16 : ℝ)^A.card := by
    rw [← mul_pow]
    norm_num
  rw [key, mul_comm ((9/16 : ℝ)^A.card) (C.card : ℝ)] at H
  have comp : (14/9 : ℝ)^A.card ≤ (C.card : ℝ) := by
    by_contra! hn
    have bad := mul_pos (sub_pos.mpr hn) (show 0 < (9/16 : ℝ)^A.card by positivity)
    nlinarith only [H,bad]
  have hc' : (C.card : ℝ) ≤ (b : ℝ)^11 := by exact_mod_cast hC
  have result : (2 : ℝ)^A.card ≤ (b : ℝ)^22 := calc
    _ ≤ ((14/9 : ℝ)^2)^A.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((14/9 : ℝ)^A.card)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 A.card]
    _ ≤ ((b : ℝ)^11)^2 := pow_le_pow_left₀ (by positivity) (comp.trans hc') 2
    _ = _ := by rw [← pow_mul]
  exact_mod_cast result

-- For a full rectangular product, the spectral multiplicity needed by
-- spectral_multiplicity_chart is at most 22 log₂(b). The ambient set
-- need only contain the product; the doubling centers may lie outside it.
theorem rectangular_spectral_multiplicity {S : Set RealL2} {b : ℕ}
    (hb : DoublingAtMost S b) {I : Type*} [Fintype I]
    (F : I → Type*) [∀ i, Nonempty (F i)] (v : (i : I) → F i → ℝ)
    (point : ((i : I) → F i) → S)
    (metric : ∀ x y, dist (point x) (point y)^2 =
      ∑ i, (v i (x i) - v i (y i))^2)
    (q : ℝ) (hq : 0 < q) (A : Finset I)
    (active : ∀ i ∈ A, ∃ a z : F i,
      |v i a-v i z| ≤ q ∧ q ≤ 128*|v i a-v i z|) :
    2^A.card ≤ b^22 := by
  classical
  have endpoints (i : I) : ∃ a z : F i, i ∈ A →
      |v i a-v i z| ≤ q ∧ q ≤ 128*|v i a-v i z| := by
    by_cases hi : i ∈ A
    · obtain ⟨a,z,h⟩ := active i hi
      exact ⟨a,z,fun _ => h⟩
    · let u := Classical.choice (inferInstance : Nonempty (F i))
      exact ⟨u,u,fun h => (hi h).elim⟩
  choose a z ha using endpoints
  let x (T : Finset I) (i : I) := if i ∈ T then z i else a i
  let p (T : Finset I) := point (x T)
  let w (i : I) := (v i (a i)-v i (z i))^2
  have sub (T U : Finset I) : cubeMiss A T U ⊆ A := fun _ h => (Finset.mem_filter.mp h).1
  have sq (T U : Finset I) (hT : T ⊆ A) (hU : U ⊆ A) :
      dist (p T) (p U)^2 = ∑ i ∈ cubeMiss A T U, w i := by
    change dist (point (x T)) (point (x U))^2 = _
    rw [metric]
    calc
      _ = ∑ i, if i ∈ cubeMiss A T U then w i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases ht : i ∈ T <;> by_cases hu : i ∈ U
        · simp [x,cubeMiss,ht,hu]
        · simp [x,w,cubeMiss,ht,hu,hT ht] <;> ring
        · simp [x,w,cubeMiss,ht,hu,hU hu]
        · simp [x,cubeMiss,ht,hu]
      _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ cubeMiss A T U), w i := by
        rw [Finset.sum_filter]
      _ = _ := by
        have e : Finset.univ.filter (fun i => i ∈ cubeMiss A T U) = cubeMiss A T U := by
          ext i
          simp
        rw [e]
  apply cube_doubling_cap hb A q hq p
  · intro T hT
    rw [sq T ∅ hT (Finset.empty_subset _)]
    have loc (i : I) (hi : i ∈ cubeMiss A T ∅) : w i ≤ q^2 := by
      have H := pow_le_pow_left₀ (abs_nonneg _) (ha i (sub T ∅ hi)).1 2
      simpa only [w,sq_abs] using H
    have H := Finset.sum_le_sum loc
    simp only [Finset.sum_const,nsmul_eq_mul] at H
    have card : ((cubeMiss A T ∅).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sub T ∅)
    exact H.trans (mul_le_mul_of_nonneg_right card (sq_nonneg q))
  · intro T hT U hU
    rw [sq T U hT hU]
    have loc (i : I) (hi : i ∈ cubeMiss A T U) : q^2 ≤ (128 : ℝ)^2*w i := by
      have H := pow_le_pow_left₀ hq.le (ha i (sub T U hi)).2 2
      simpa only [w,mul_pow,sq_abs] using H
    simpa only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] using Finset.sum_le_sum loc
```
