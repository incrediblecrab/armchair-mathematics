```lean
namespace OddSpectrumCompression

open Set Filter

variable {ι : Type*} [Fintype ι]

private def e (j : ℕ) := 2*j + 1

/-- Index zero is the singleton level, index one the cubic level, etc. -/
noncomputable def mass (f : Cube ι → ℝ) (j : ℕ) : ℝ := by
  classical
  exact ∑ s : Finset ι, if s.card = e j then fourierCoeff f s else 0

private def value (u : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ u, c i * x ^ e i

private def BoundedOnUnit (u : Finset ℕ) (c : ℕ → ℝ) :=
  ∀ x ∈ Icc (0 : ℝ) 1, |value u c x| ≤ 1

private theorem mass_zero (f : Cube ι → ℝ) : mass f 0 = singletonSum f := by
  classical
  have row (s : Finset ι) :
      (if s.card = e 0 then fourierCoeff f s else 0) =
        ∑ i : ι, if s = {i} then fourierCoeff f {i} else 0 := by
    by_cases h : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp [e]
    · have hn (i : ι) : s ≠ {i} := by
        rintro rfl
        simp at h
      simp [e, h, hn]
  unfold mass singletonSum
  simp_rw [row]
  rw [Finset.sum_comm]
  simp

private noncomputable def diag (f : Cube ι → ℝ) (t : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * t ^ s.card

private noncomputable def tilted (f : Cube ι → ℝ) (t : ℝ) : ℝ := by
  classical
  exact average (fun x => f x * CylinderCharge.density (fun _ : ι => t) x)

private theorem diag_eq (f : Cube ι → ℝ) (t : ℝ) :
    diag f t = tilted f t := by
  classical
  have hx (x : Cube ι) : CylinderCharge.density (fun _ : ι => t) x =
      ∑ s : Finset ι, character s x * t ^ s.card := by
    simp [CylinderCharge.density, Finset.prod_one_add, Finset.prod_mul_distrib,
      character, mul_comm]
  unfold diag tilted
  calc
    _ = ∑ s : Finset ι, (Fintype.card (Cube ι) : ℝ)⁻¹ *
          ∑ x : Cube ι, f x * (character s x * t ^ s.card) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul]
    _ = _ := by
      unfold average
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [hx, Finset.mul_sum]

private theorem diag_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (t : ℝ) (ht : -1 ≤ t) (ht' : t ≤ 1) : |diag f t| ≤ 1 := by
  classical
  let w : Cube ι → ℝ := CylinderCharge.density (fun _ : ι => t)
  have hw (x : Cube ι) : 0 ≤ w x := by
    change 0 ≤ ∏ i, (1 + t * sign (x i))
    apply Finset.prod_nonneg
    intro i _
    cases hi : x i <;> simp [sign, hi] <;> linarith
  have hm : average w = 1 := by
    simpa [w, character] using
      CylinderCharge.density_character (fun _ : ι => t) (∅ : Finset ι)
  have hn : average (fun x => -(w x)) = -1 := by
    rw [← hm]
    simp [average, Finset.sum_neg_distrib]
  have monoAvg (g h : Cube ι → ℝ) (hle : ∀ x, g x ≤ h x) : average g ≤ average h := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)
  rw [diag_eq]
  change |average (fun x => f x * w x)| ≤ 1
  apply abs_le.mpr
  constructor
  · rw [← hn]
    apply monoAvg
    intro x
    rcases hf x with h | h <;> rw [h] <;> linarith [hw x]
  · rw [← hm]
    apply monoAvg
    intro x
    rcases hf x with h | h <;> rw [h] <;> linarith [hw x]

private theorem bounded_mass (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ℕ) (hu : ∀ j, j ∉ u → mass f j = 0) :
    BoundedOnUnit u (mass f) := by
  classical
  intro x hx
  let v := u ∪ Finset.range (Fintype.card ι + 1)
  have evalEq : value u (mass f) x = (diag f x - diag f (-x))/2 := by
    calc
      _ = ∑ i ∈ v, mass f i * x ^ e i := by
        apply Finset.sum_subset (show u ⊆ v from Finset.subset_union_left)
        intro i _ hi
        rw [hu i hi, zero_mul]
      _ = ∑ s : Finset ι, (fourierCoeff f s * x^s.card -
          fourierCoeff f s * (-x)^s.card)/2 := by
        simp only [mass, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rcases Nat.even_or_odd s.card with he | ho
        · have hn (i : ℕ) : s.card ≠ e i := by
            obtain ⟨j,hj⟩ := he
            unfold e
            omega
          simp [hn, he.neg_pow]
        · obtain ⟨j, hj⟩ := ho
          have hcard : s.card = e j := by unfold e; omega
          have hjv : j ∈ v := Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr (by
            have := Finset.card_le_univ s
            unfold e at hcard
            omega)))
          have hneg : (-x)^s.card = -(x^s.card) := by
            rw [hcard]
            exact (show Odd (e j) from ⟨j, rfl⟩).neg_pow x
          rw [Finset.sum_eq_single j]
          · rw [if_pos hcard, ← hcard, hneg]
            ring
          · intro i _ hij
            have hne : s.card ≠ e i := by unfold e at *; omega
            simp [hne]
          · exact fun h => (h hjv).elim
      _ = _ := by
        simp only [diag, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [evalEq, abs_le]
  have hp := abs_le.mp (diag_bound f hf x (by linarith [hx.1]) hx.2)
  have hn := abs_le.mp (diag_bound f hf (-x) (by linarith [hx.2]) (by linarith [hx.1]))
  constructor <;> linarith [hp.1, hp.2, hn.1, hn.2]

private theorem maximum_bound (A : ℝ) (hA : 0 ≤ A) (g : ℝ → ℝ)
    (hc : Continuous g) (g0 : g 0 = 0) (g1 : g 1 = 0)
    (crit : ∀ x : ℝ, 0 < x → x < 1 → deriv g x = 0 → A*g x ≤ 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, A*g x ≤ 1 := by
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hc.continuousOn
  have hb : A*g y ≤ 1 := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, g0, mul_zero]; norm_num
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rw [h', g1, mul_zero]; norm_num
    have hl : IsLocalMax g y := by
      filter_upwards [Icc_mem_nhds h h'] with z hz
      exact hm hz
    exact crit y h h' hl.deriv_eq_zero
  exact fun _ hx => (mul_le_mul_of_nonneg_left (hm hx) hA).trans hb

private theorem finite_deriv (u : Finset ℕ) (g : ℕ → ℝ → ℝ) (d : ℕ → ℝ)
    (x : ℝ) (hd : ∀ i, HasDerivAt (g i) (d i) x) :
    HasDerivAt (fun y => ∑ i ∈ u, g i y) (∑ i ∈ u, d i) x := by
  induction u using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hd i).add ih

/-- Lower an occupied exponent to an unoccupied nonlinear exponent. The
correction `G` solves `A G - x G' = p` with zero boundary values. -/
private theorem lower_one (u : Finset ℕ) (c : ℕ → ℝ) (a b : ℕ)
    (hu : 0 ∈ u) (ha : a ∉ u) (hb : b ∈ u) (hab : a < b)
    (H : BoundedOnUnit u c) :
    ∃ w : ℕ → ℝ, w 0 = c 0 ∧ BoundedOnUnit (insert a (u.erase b)) w := by
  classical
  let A : ℝ := e a
  let B : ℝ := e b
  have ha0 : a ≠ 0 := by rintro rfl; exact ha hu
  have hA : 1 < A := by
    dsimp only [A]
    exact_mod_cast (show 1 < e a by unfold e; omega)
  have hAB : A < B := by
    dsimp only [A,B]
    exact_mod_cast (show e a < e b by unfold e; omega)
  have den (i : ℕ) (hi : i ∈ u) : A - (e i : ℝ) ≠ 0 := by
    have hne : a ≠ i := by rintro rfl; exact ha hi
    apply sub_ne_zero.mpr
    dsimp only [A]
    exact_mod_cast (show e a ≠ e i by unfold e; omega)
  let v (i : ℕ) := c i / (A - (e i : ℝ))
  let G (x : ℝ) := ∑ i ∈ u, v i * (x^e i - x^e a)
  let D (x : ℝ) := ∑ i ∈ u, v i * ((e i : ℝ)*x^(e i-1) - A*x^(e a-1))
  have hd (x : ℝ) : HasDerivAt G (D x) x := by
    apply finite_deriv
    intro i
    exact ((hasDerivAt_pow (e i) x).sub (hasDerivAt_pow (e a) x)).const_mul (v i)
  have ode (x : ℝ) : A*G x - x*D x = value u c x := by
    dsimp only [G, D, value]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have p (j : ℕ) : x * x^(e j-1) = x^e j := by simp [e, pow_succ, mul_comm]
    calc
      _ = v i * ((A - (e i : ℝ)) * x^e i) := by
        rw [← p i, ← p a]
        ring
      _ = _ := by rw [← mul_assoc]; exact congrArg (· * x^e i) (div_mul_cancel₀ _ (den i hi))
  have g0 : G 0 = 0 := by simp [G, e]
  have g1 : G 1 = 0 := by simp [G]
  have cont : Continuous G := by dsimp only [G]; fun_prop
  have side (s : ℝ) (hs : ∀ x ∈ Icc (0 : ℝ) 1, s * value u c x ≤ 1) :
      ∀ x ∈ Icc (0 : ℝ) 1, A * (s * G x) ≤ 1 := by
    apply maximum_bound A (by linarith) (fun x => s * G x)
      (continuous_const.mul cont) (by simp [g0]) (by simp [g1])
    intro x hx hx' hcrit
    have hd' := ((hd x).const_mul s).deriv
    change deriv (fun y => s * G y) x = s * D x at hd'
    have hz : s * D x = 0 := hd'.symm.trans hcrit
    calc
      _ = s * (A*G x - x*D x) + x*(s*D x) := by ring
      _ ≤ _ := by rw [ode, hz, mul_zero, add_zero]; exact hs x ⟨hx.le,hx'.le⟩
  have mg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (A-1) * |G x| ≤ 1 := by
    have hp := side 1 (fun t ht => by simpa using (abs_le.mp (H t ht)).2) x hx
    have hn := side (-1) (fun t ht => by
      have := (abs_le.mp (H t ht)).1
      linarith) x hx
    rcases le_or_gt 0 (G x) with h | h
    · rw [abs_of_nonneg h]; nlinarith only [hp,h]
    · rw [abs_of_neg h]; nlinarith only [hn,h]
  let scale := (A-1)/(B-1)
  let w (i : ℕ) := scale * (c i + (B-A)*v i)
  let q (i : ℕ) := if i = a then (-scale*(B-A))*(∑ j ∈ u, v j) else w i
  have wb : w b = 0 := by
    change scale * (c b + (B-A)*(c b/(A-B))) = 0
    field_simp [sub_ne_zero.mpr hAB.ne] <;> ring
  have q0 : q 0 = c 0 := by
    simp only [q, if_neg ha0.symm, w, v, show (e 0 : ℝ) = 1 by norm_num [e]]
    dsimp only [scale]
    field_simp [show B-1 ≠ 0 by linarith, show A-1 ≠ 0 by linarith] <;> ring
  refine ⟨q,q0,?_⟩
  intro x hx
  have ha' : a ∉ u.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  have htail : (∑ i ∈ u.erase b, q i * x^e i) = ∑ i ∈ u, w i * x^e i := by
    calc
      _ = ∑ i ∈ u.erase b, w i * x^e i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hn : i ≠ a := by rintro rfl; exact ha' hi
        simp only [q, if_neg hn]
      _ = _ := by
        rw [← Finset.sum_erase_add u (fun i => w i * x^e i) hb]
        simp [wb]
  have expn : value (insert a (u.erase b)) q x =
      scale*(value u c x + (B-A)*G x) := by
    calc
      _ = ∑ i ∈ u, ((-scale*(B-A)*v i)*x^e a + w i*x^e i) := by
        rw [value, Finset.sum_insert ha', htail, Finset.sum_add_distrib]
        simp only [q, if_pos rfl, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by
        simp only [value, G, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [w]
        ring
  rw [expn, abs_mul, abs_of_nonneg (show 0 ≤ scale from div_nonneg (by linarith) (by linarith))]
  have hG := (le_div_iff₀ (show 0 < A-1 by linarith)).mpr
    (show |G x|*(A-1) ≤ 1 by simpa only [mul_comm] using mg x hx)
  have sc : 0 ≤ scale := div_nonneg (by linarith) (by linarith)
  calc
    _ ≤ scale*(|value u c x| + |(B-A)*G x|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) sc
    _ ≤ scale*(1 + (B-A)*(1/(A-1))) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hAB.le)]
      exact mul_le_mul_of_nonneg_left (add_le_add (H x hx)
        (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hAB.le))) sc
    _ = 1 := by
      dsimp only [scale]
      field_simp [show B-1 ≠ 0 by linarith, show A-1 ≠ 0 by linarith] <;> ring

private theorem compress (N : ℕ) (u : Finset ℕ) (c : ℕ → ℝ) (h0 : 0 ∈ u)
    (hc : u.card ≤ N) (H : BoundedOnUnit u c) :
    ∃ w : ℕ → ℝ, w 0 = c 0 ∧ BoundedOnUnit (Finset.range N) w := by
  classical
  by_cases sub : u ⊆ Finset.range N
  · let w (i : ℕ) := if i ∈ u then c i else 0
    refine ⟨w, by simp [w,h0], ?_⟩
    intro x hx
    have he : value u c x = value (Finset.range N) w x := by
      calc
        _ = ∑ i ∈ u, w i * x^e i :=
          Finset.sum_congr rfl fun i hi => by simp [w,hi]
        _ = _ := Finset.sum_subset sub (fun i _ hi => by simp [w,hi])
    rw [← he]
    exact H x hx
  have nsub : ¬ Finset.range N ⊆ u := by
    intro hn
    have eq := Finset.eq_of_subset_of_card_le hn (by simpa using hc)
    exact sub eq.ge
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ u, b ∉ Finset.range N := by
    by_contra! h
    exact sub (by intro i hi; simpa using h i hi)
  obtain ⟨a,ha',ha⟩ : ∃ a ∈ Finset.range N, a ∉ u := by
    by_contra! h
    exact nsub (by intro i hi; exact h i hi)
  have haN := Finset.mem_range.mp ha'
  have hbN : N ≤ b := by simpa using hb'
  have hab : a < b := by omega
  have haer : a ∉ u.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  obtain ⟨v,hv,Hv⟩ := lower_one u c a b h0 ha hb hab H
  have non : 0 < u.card := Finset.card_pos.mpr ⟨0,h0⟩
  have hz : 0 ∈ insert a (u.erase b) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,h0⟩)
  have small : (insert a (u.erase b)).card ≤ N := by
    simp [haer, Finset.card_erase_of_mem hb]
    omega
  obtain ⟨w,hw,Hw⟩ := compress N (insert a (u.erase b)) v hz small Hv
  exact ⟨w,hw.trans hv,Hw⟩
termination_by ∑ i ∈ u, i
decreasing_by
  rw [Finset.sum_insert haer]
  have hh := Finset.sum_erase_add u (fun i : ℕ => i) hb
  omega

/-- Gaps in the occupied odd levels can all be removed, preserving the
singleton sum and the unit bound. The resulting polynomial need not itself
be the diagonal of a Boolean function. -/
theorem compress_odd_levels (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ℕ) (hu : 0 ∈ u) (hcover : ∀ i, i ∉ u → mass f i = 0)
    (N : ℕ) (hN : u.card ≤ N) :
    ∃ c : ℕ → ℝ, c 0 = singletonSum f ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |∑ j ∈ Finset.range N, c j * x^(2*j+1)| ≤ 1 := by
  obtain ⟨c,hc,H⟩ := compress N u (mass f) hu hN (bounded_mass f hf u hcover)
  exact ⟨c,hc.trans (mass_zero f),H⟩

/-- Two occupied odd nonlinear levels, at arbitrary exponents, cannot
give a violating gate of degree at least 25. -/
theorem sharp_two_nonlinear_levels (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ℕ) (hu : 0 ∈ u) (hcover : ∀ i, i ∉ u → mass f i = 0)
    (hs : u.card ≤ 3) (hd : 25 ≤ fourierDegree f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  obtain ⟨c,hc,H⟩ := compress_odd_levels f hf u hu hcover 3 hs
  let p (x : ℝ) := c 0*x + c 1*x^3 + c 2*x^5
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |p x| ≤ 1 := by
    simpa [p, Finset.sum_range_succ] using H x hx
  let z := Real.sqrt 5
  have z2 : z^2 = 5 := Real.sq_sqrt (by norm_num)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have zlo : 1 ≤ z := by nlinarith only [z0,z2,sq_nonneg (z-1)]
  have zhi : z ≤ 3 := by nlinarith only [z2,sq_nonneg (z-3)]
  let x := (z-1)/4
  let y := (z+1)/4
  let A := (12+4*z)/5
  let B := (12-4*z)/5
  have hx := (abs_le.mp (hp x ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)).2
  have hy := (abs_le.mp (hp y ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩)).1
  have he := (abs_le.mp (hp 1 (by constructor <;> norm_num))).2
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have z3 : z^3 = 5*z := by rw [pow_succ,z2]
  have z4 : z^4 = 25 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,z2]; norm_num
  have z5 : z^5 = 25*z := by rw [pow_succ,z4]
  have z6 : z^6 = 125 := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,z2]; norm_num
  have recover : A*p x - B*p y + p 1/5 = c 0 := by
    dsimp only [A,B,p,x,y]
    ring_nf <;> simp only [z2,z3,z4,z5,z6] <;> ring
  have sumw : A+B = 24/5 := by dsimp [A,B]; ring
  calc
    singletonSum f = c 0 := hc.symm
    _ ≤ 5 := by
      linarith only [recover, sumw, mul_le_mul_of_nonneg_left hx hA,
        mul_le_mul_of_nonneg_left hy hB, he]
    _ = Real.sqrt (25 : ℝ) := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hd)

end OddSpectrumCompression
```
