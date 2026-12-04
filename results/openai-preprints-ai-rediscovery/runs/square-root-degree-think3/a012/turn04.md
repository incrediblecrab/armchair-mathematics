```lean
namespace OddKernel

private theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (y i) * sign (x i)) := by
            simp [character, Finset.prod_mul_distrib]
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          norm_num [pack_sign_sq, Cube]
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := (Fintype.card (Cube ι) : ℝ)⁻¹
  symm
  calc
    _ = ∑ s : Finset ι, ∑ y : Cube ι,
        (c * f y) * (character s y * character s x) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
          simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ y : Cube ι, (c * f y) * ∑ s : Finset ι, character s y * character s x := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = (c * f x) * (Fintype.card (Cube ι) : ℝ) := by
          simp_rw [kernel]
          simp [mul_ite]
    _ = f x := by
          have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
          dsimp [c]
          field_simp [hc]

def Invisible {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (m : Cube ι) : Prop :=
  ∀ s : Finset ι, fourierCoeff f s ≠ 0 → Odd s.card → 3 ≤ s.card → character s m = 1

private theorem char_mul {ι : Type*} (s : Finset ι) (m x : Cube ι) :
    character s (delayReflect m x) = character s m * character s x := by
  calc
    _ = 1 * character s (delayReflect m x) := (one_mul _).symm
    _ = (character s m * character s m) * character s (delayReflect m x) := by
      rw [cut_char_self]
    _ = _ := by rw [mul_assoc, ← delay_reflect_char m x s]

private def opp {ι : Type*} (x : Cube ι) := delayReflect (fun _ => true) x

private theorem char_opp {ι : Type*} (s : Finset ι) (x : Cube ι) :
    character s (opp x) = (if Even s.card then (1:ℝ) else -1) * character s x := by
  rw [opp, char_mul]
  have h : character s (fun _ => true) = if Even s.card then (1:ℝ) else -1 := by
    rw [character, Finset.prod_const, pack_sign_pow]
    rfl
  rw [h]

private noncomputable def delta {ι : Type*} (f : Cube ι → ℝ) (m x : Cube ι) : ℝ :=
  (f x - f (opp x) - (f (delayReflect m x) - f (opp (delayReflect m x)))) / 2

private theorem delta_eq {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (m x : Cube ι)
    (hm : Invisible f m) :
    delta f m x = 2 * ∑ i, if m i then fourierCoeff f {i} * sign (x i) else 0 := by
  classical
  let q (s : Finset ι) :=
    fourierCoeff f s * character s x * (1 - (if Even s.card then (1:ℝ) else -1)) *
      (1 - character s m) / 2
  have hδ : delta f m x = ∑ s, q s := by
    unfold delta
    rw [inversion f x, inversion f (opp x), inversion f (delayReflect m x),
      inversion f (opp (delayReflect m x))]
    simp only [char_opp, char_mul, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [q]
    ring
  let e : ι ↪ Finset ι := ⟨fun i => {i}, by intro i j h; simpa using h⟩
  calc
    _ = ∑ s, q s := hδ
    _ = ∑ s ∈ Finset.univ.map e, q s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have h1 : s.card ≠ 1 := by
        intro h
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
        exact hs (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
      by_cases hz : fourierCoeff f s = 0
      · simp [q, hz]
      rcases Nat.even_or_odd s.card with he | ho
      · simp [q, he]
      · have h3 : 3 ≤ s.card := by obtain ⟨k, hk⟩ := ho; omega
        simp [q, hm s hz ho h3]
    _ = _ := by
      rw [Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change q {i} = _
      cases hi : m i <;> cases hx : x i <;>
        norm_num [q, character, hi, hx, sign] <;> ring

private theorem half_pair (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    ∃ z : ℤ, (a-b)/2 = (z:ℝ) ∧ (-1:ℝ) ≤ z ∧ (z:ℝ) ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem delta_range {ι : Type*} (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m x : Cube ι) : (∃ z : ℤ, delta f m x = (z:ℝ)) ∧ delta f m x ≤ 2 := by
  obtain ⟨a, ha, la, ua⟩ := half_pair _ _ (hf x) (hf (opp x))
  obtain ⟨b, hb, lb, ub⟩ := half_pair _ _ (hf (delayReflect m x)) (hf (opp (delayReflect m x)))
  unfold delta
  refine ⟨⟨a-b, ?_⟩, ?_⟩
  · push_cast
    linarith only [ha,hb]
  · linarith only [ha,hb,ua,lb]

theorem cut_mass {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : Cube ι) (hm : Invisible f m) :
    (∑ i, if m i then |fourierCoeff f {i}| else 0) ≤ 1 := by
  classical
  let x (i : ι) := decide (fourierCoeff f {i} < 0)
  have orient (i : ι) : fourierCoeff f {i} * sign (x i) = |fourierCoeff f {i}| := by
    by_cases h : fourierCoeff f {i} < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have h := (delta_range f hf m x).2
  rw [delta_eq f m x hm] at h
  simp_rw [orient] at h
  linarith only [h]

theorem cut_quarter {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : Cube ι) (hm : Invisible f m) (i : ι) (hi : m i = true) :
    ∃ z : ℤ, 4 * fourierCoeff f {i} = (z : ℝ) := by
  classical
  let x : Cube ι := fun _ => false
  let y : Cube ι := Function.update x i true
  obtain ⟨z, hz⟩ := (delta_range f hf m x).1
  obtain ⟨w, hw⟩ := (delta_range f hf m y).1
  have pt (j : ι) :
      (if m j then fourierCoeff f {j} * sign (x j) else 0) -
        (if m j then fourierCoeff f {j} * sign (y j) else 0) =
      if j = i then 2 * fourierCoeff f {i} else 0 := by
    by_cases h : j = i
    · subst j
      simp [x, y, hi, sign] <;> ring
    · simp [y, Function.update_of_ne h, h]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => pt j)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [delta_eq f m x hm] at hz
  rw [delta_eq f m y hm] at hw
  refine ⟨z-w, ?_⟩
  push_cast
  linarith only [hz,hw,hsum]

theorem mobile_mass {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (U : Finset ι) (hu : ∀ i ∈ U, ∃ m : Cube ι, Invisible f m ∧ m i = true) :
    (∑ i ∈ U, |fourierCoeff f {i}|) ≤ 7/4 := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let w (m : Cube ι) : ℝ := if Invisible f m then 1 else 0
  let l (m : Cube ι) (i : ι) : ℝ := if m i then a i else 0
  have wan (m : Cube ι) : 0 ≤ w m := by by_cases h : Invisible f m <;> simp [w,h]
  have lan (m : Cube ι) (i : ι) : 0 ≤ l m i := by
    cases h : m i <;> simp [l,h,a]
  have invariant (k m : Cube ι) (hk : Invisible f k) : w (delayReflect k m) = w m := by
    have H : Invisible f (delayReflect k m) ↔ Invisible f m := by
      constructor <;> intro H s hs ho h3
      · simpa [char_mul, hk s hs ho h3] using H s hs ho h3
      · simp [char_mul, hk s hs ho h3, H s hs ho h3]
    simp only [w, H]
  have half (i : ι) (hi : i ∈ U) :
      2 * (∑ m : Cube ι, w m * l m i) = (∑ m : Cube ι, w m) * a i := by
    obtain ⟨k, hk, hki⟩ := hu i hi
    let g (m : Cube ι) := w m * l m i
    have pt (m : Cube ι) : g m + g (delayReflect k m) = w m * a i := by
      dsimp only [g]
      rw [invariant k m hk]
      have hbit : delayReflect k m i = !(m i) := by simp [delayReflect, hki]
      cases h : m i <;> simp [l,hbit,h]
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl fun m _ => pt m
    rw [Finset.sum_add_distrib, (delayReflect k).sum_comp g, ← Finset.sum_mul] at H
    change 2 * (∑ m, g m) = _
    linarith only [H]
  have each (m : Cube ι) : w m * (∑ i ∈ U, l m i) ≤ w m := by
    by_cases h : Invisible f m
    · simp only [w, if_pos h, one_mul]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        (fun i _ _ => lan m i)).trans (cut_mass f hf m h)
    · simp [w,h]
  let z₀ : Cube ι := fun _ => false
  have zinv : Invisible f z₀ := by
    intro s _ _ _
    simp [character,z₀,sign]
  have strict : (∑ m : Cube ι, w m * (∑ i ∈ U, l m i)) < ∑ m : Cube ι, w m := by
    apply Finset.sum_lt_sum (fun m _ => each m)
    exact ⟨z₀, Finset.mem_univ _, by simp [w,zinv,l,z₀]⟩
  have pool : 2 * (∑ m : Cube ι, w m * (∑ i ∈ U, l m i)) =
      (∑ m : Cube ι, w m) * (∑ i ∈ U, a i) := by
    calc
      _ = ∑ i ∈ U, 2 * ∑ m : Cube ι, w m * l m i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i ∈ U, (∑ m : Cube ι, w m) * a i :=
        Finset.sum_congr rfl fun i hi => half i hi
      _ = _ := (Finset.mul_sum ..).symm
  have small : (∑ i ∈ U, a i) < 2 := by
    by_contra! h
    have hw : 0 ≤ ∑ m : Cube ι, w m := Finset.sum_nonneg fun m _ => wan m
    have H := mul_le_mul_of_nonneg_left h hw
    linarith only [strict,pool,H]
  have qi (i : ι) (hi : i ∈ U) : ∃ z : ℤ, 4 * a i = (z:ℝ) := by
    obtain ⟨m, hm, hmi⟩ := hu i hi
    obtain ⟨z, hz⟩ := cut_quarter f hf m hm i hmi
    refine ⟨|z|, ?_⟩
    rw [Int.cast_abs, ← hz, abs_mul]
    norm_num [a]
  let z (i : ι) : ℤ := if h : i ∈ U then (qi i h).choose else 0
  have quant : 4 * (∑ i ∈ U, a i) = ((∑ i ∈ U, z i : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [z,hi] using (qi i hi).choose_spec
  have hz : (∑ i ∈ U, z i) < 8 := by
    exact_mod_cast (show ((∑ i ∈ U, z i : ℤ) : ℝ) < 8 by linarith only [quant,small])
  have hz' : ((∑ i ∈ U, z i : ℤ) : ℝ) ≤ 7 := by
    exact_mod_cast (show (∑ i ∈ U, z i) ≤ 7 by omega)
  change (∑ i ∈ U, a i) ≤ 7/4
  linarith only [quant,hz']

private theorem sum_of_unit {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hf : IsBoolean f) (i : ι) (hi : fourierCoeff f {i} = 1) :
    singletonSum f = 1 := by
  classical
  unfold singletonSum
  rw [Finset.sum_eq_single i]
  · exact hi
  · intro j _ hj
    have hne : ({j} : Finset ι) ∉ ({({i} : Finset ι)} : Finset (Finset ι)) := by
      simpa using hj
    have H := cut_bessel f hf (insert ({j} : Finset ι) {({i} : Finset ι)})
    rw [Finset.sum_insert hne, Finset.sum_singleton, hi] at H
    by_contra h
    nlinarith only [H, sq_pos_of_ne_zero h]
  · simp

/-- For an aligned antipodal gate, an invisible flip moving a positive singleton
produces a fold with singleton sum `2*L-2`. Thus if `L>2`, eliminating an input
strictly improves the objective without increasing degree. -/
set_option maxHeartbeats 800000 in
theorem odd_mobile_fold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (ho : ∀ x : Cube ι, f (fun i => !(x i)) = -f x)
    (ha : ∀ i, 0 ≤ fourierCoeff f {i}) (hL : 1 < singletonSum f)
    (m : Cube ι) (hm : Invisible f m)
    (hmv : ∃ i, m i = true ∧ 0 < fourierCoeff f {i}) :
    ∃ i j : ι, i ≠ j ∧ fourierCoeff f {i} = 1/2 ∧ fourierCoeff f {j} = 1/2 ∧
      singletonSum (fun x => f (Function.update x j (!(x i)))) = 2 * singletonSum f - 2 ∧
      fourierDegree (fun x => f (Function.update x j (!(x i)))) ≤ fourierDegree f := by
  classical
  let w (i : ι) : ℝ := if m i then fourierCoeff f {i} else 0
  let T (x : Cube ι) := ∑ i, w i * sign (x i)
  have hop (x : Cube ι) : f (opp x) = -f x := ho x
  have diff (x : Cube ι) : f x - f (delayReflect m x) = 2 * T x := by
    have H := delta_eq f m x hm
    simp only [delta, hop] at H
    simp only [T, w, ite_mul, zero_mul]
    linarith only [H]
  have trit (x : Cube ι) : T x = -1 ∨ T x = 0 ∨ T x = 1 := by
    have h := diff x
    rcases hf x with hx | hx <;> rcases hf (delayReflect m x) with hy | hy <;>
      rw [hx,hy] at h <;>
      first | (left; linarith only [h]) | (right; left; linarith only [h]) |
        (right; right; linarith only [h])
  have nn (i : ι) : 0 ≤ w i := by cases h : m i <;> simp [w,h,ha]
  have val (i : ι) (hp : 0 < w i) : w i = fourierCoeff f {i} := by
    cases h : m i with
    | false => simp [w,h] at hp
    | true => simp [w,h]
  let z : Cube ι := fun _ => false
  obtain ⟨i, hmi, hpi⟩ := hmv
  have pi : 0 < w i := by simpa [w,hmi] using hpi
  have sz : T z = ∑ k, w k := by simp [T,z,sign]
  have sum1 : (∑ k, w k) = 1 := by
    have lb : w i ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i)
    rcases trit z with h | h | h <;> linarith only [lb,pi,sz,h]
  have flip (k : ι) : T (Function.update z k true) = 1 - 2*w k := by
    have pt (j : ι) : w j * sign (Function.update z k true j) =
        w j - (if j = k then 2*w k else 0) := by
      by_cases he : j = k
      · subst j
        simp [sign] <;> ring
      · simp [Function.update_of_ne he, he, z, sign]
    simp only [T, pt, Finset.sum_sub_distrib, sum1, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have lower (k : ι) (hk : 0 < w k) : 1/2 ≤ w k := by
    rcases trit (Function.update z k true) with h | h | h <;>
      rw [flip] at h <;> linarith only [h,hk]
  obtain ⟨j, hji, pj⟩ : ∃ j, j ≠ i ∧ 0 < w j := by
    by_contra! hn
    have hs : (∑ j, w j) = w i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact le_antisymm (hn j hj) (nn j)
      · simp
    have hone : fourierCoeff f {i} = 1 := (val i pi).symm.trans (hs.symm.trans sum1)
    linarith only [sum_of_unit f hf i hone,hL]
  have hij := Ne.symm hji
  have cap : w i + w j ≤ 1 := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset ι)) (fun k _ _ => nn k)
    simpa [hij,sum1] using H
  have ai : fourierCoeff f {i} = 1/2 := by
    rw [← val i pi]
    linarith only [cap,lower i pi,lower j pj]
  have aj : fourierCoeff f {j} = 1/2 := by
    rw [← val j pj]
    linarith only [cap,lower i pi,lower j pj]
  let fp (x : Cube ι) := f (foldPoint i j false x)
  have unit : fourierCoeff fp {i} = 1 := calc
    _ = fourierCoeff f {i} + sign false * fourierCoeff f {j} := by
      simpa [fp] using fold_coeff_away f hij (b := false) (S := {i}) (by simp [hji])
    _ = _ := by norm_num [ai,aj,sign]
  have hs : singletonSum (fun x => f (foldPoint i j false x)) = 1 :=
    sum_of_unit fp (fun x => hf _) i unit
  have hp := fold_singletonSum f hij false
  rw [hs] at hp
  refine ⟨i,j,hij,ai,aj,?_,fold_degree f hij true⟩
  change singletonSum (fun x => f (foldPoint i j true x)) = _
  rw [fold_singletonSum f hij true]
  norm_num [sign,aj] at hp ⊢ <;> linarith only [hp]

end OddKernel
```
