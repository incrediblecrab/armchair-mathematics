```lean
namespace CrossBernstein

open Polynomial

private noncomputable def wave : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 3 - C 4 * X
  | m+2 => (C 2 - C 4 * X) * wave (m+1) - wave m

private theorem scale_deg (c : ℝ) (p : ℝ[X]) :
    (C c * p).natDegree ≤ p.natDegree :=
  natDegree_mul_le.trans (by simp)

private theorem small_deg (c : ℝ) : (C c - C 4 * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((scale_deg _ _).trans (by simp)))

private theorem wave_deg : ∀ m : ℕ, (wave m).natDegree ≤ m
  | 0 => by simp [wave]
  | 1 => small_deg 3
  | m+2 => by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans
        ((Nat.add_le_add (small_deg 2) (wave_deg (m+1))).trans (by omega))
    · exact (wave_deg m).trans (by omega)

private theorem wave_zero : ∀ m : ℕ, (wave m).eval 0 = 2*(m : ℝ)+1
  | 0 => by simp [wave]
  | 1 => by norm_num [wave]
  | m+2 => by
    simp only [wave, eval_sub, eval_mul, eval_C, eval_X, wave_zero (m+1), wave_zero m]
    push_cast
    ring

private theorem sin_step (t z : ℝ) :
    Real.sin (z + 2*t) = (2-4*(Real.sin t)^2)*Real.sin z - Real.sin (z-2*t) := by
  have hc : Real.cos (2*t) = 1-2*(Real.sin t)^2 := by
    rw [Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  rw [Real.sin_add, Real.sin_sub, hc]
  ring

private theorem wave_sin (t : ℝ) : ∀ m : ℕ,
    Real.sin t * (wave m).eval ((Real.sin t)^2) = Real.sin ((2*(m:ℝ)+1)*t)
  | 0 => by simp [wave]
  | 1 => by
    have h := sin_step t t
    rw [show t-2*t = -t by ring, Real.sin_neg] at h
    simp only [wave, eval_sub, eval_C, eval_mul, eval_X]
    rw [show (2*((1:ℕ):ℝ)+1)*t = t+2*t by norm_num <;> ring, h]
    ring
  | m+2 => by
    let z := (2*((m+1:ℕ):ℝ)+1)*t
    have hp : (2*((m+2:ℕ):ℝ)+1)*t = z+2*t := by dsimp [z]; push_cast; ring
    have hm : z-2*t = (2*(m:ℝ)+1)*t := by dsimp [z]; push_cast; ring
    rw [hp, sin_step t z, hm]
    dsimp only [z]
    rw [← wave_sin t (m+1), ← wave_sin t m]
    simp only [wave, eval_sub, eval_mul, eval_C, eval_X]
    ring

private theorem root_between (p : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hs : p.eval a * p.eval b < 0) :
    ∃ z, a < z ∧ z < b ∧ p.eval z = 0 := by
  have h : ∃ z ∈ Set.Icc a b, p.eval z = 0 := by
    rcases mul_neg_iff.mp hs with h | h
    all_goals
      obtain ⟨h₁,h₂⟩ := h
      first
      | exact intermediate_value_Icc hab.le p.continuous.continuousOn ⟨by linarith, by linarith⟩
      | exact intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨z, ⟨hz,hz'⟩, he⟩ := h
  refine ⟨z, lt_of_le_of_ne hz ?_, lt_of_le_of_ne hz' ?_, he⟩ <;>
    rintro rfl <;> simp [he] at hs

private theorem oscillations (p : ℝ[X]) (hp : p ≠ 0) (v : ℕ → ℝ) (N : ℕ)
    (step : ∀ j, j < N → v j < v (j+1) ∧ p.eval (v j) * p.eval (v (j+1)) < 0) :
    N ≤ p.natDegree := by
  classical
  let R (j : ℕ) := p.roots.toFinset.filter (fun z => z ≤ v j)
  have count (j : ℕ) (hj : j ≤ N) : j ≤ (R j).card := by
    induction j with
    | zero => omega
    | succ j ih =>
      have ⟨hv,hs⟩ := step j (by omega)
      obtain ⟨z,h₁,h₂,hz⟩ := root_between p _ _ hv hs
      have hzr : z ∈ p.roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hp]
        change p.eval z = 0
        exact hz
      have hn : z ∉ R j := fun h => (not_le_of_gt h₁) (Finset.mem_filter.mp h).2
      have hsub : insert z (R j) ⊆ R (j+1) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with e | e
        · subst a
          exact Finset.mem_filter.mpr ⟨hzr,h₂.le⟩
        · obtain ⟨hu,ht⟩ := Finset.mem_filter.mp e
          exact Finset.mem_filter.mpr ⟨hu,ht.trans hv.le⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at hcard
      have := ih (by omega)
      omega
  exact (count N le_rfl).trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)))

theorem odd_origin (m : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ m)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |s * q.eval (s^2)| ≤ 1) :
    q.eval 0 ≤ 2*(m : ℝ)+1 := by
  let D := 2*(m : ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  by_contra! hgt
  change D < q.eval 0 at hgt
  let θ (j : ℕ) := (((j:ℝ)+1/2)*Real.pi)/D
  let x (j : ℕ) := Real.sin (θ j)
  have tp (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
  have tu (j : ℕ) (hj : j ≤ m) : θ j ≤ Real.pi/2 := by
    apply (div_le_iff₀ hD).mpr
    have h := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ m by exact_mod_cast hj) Real.pi_pos.le
    dsimp only [D]
    linarith only [h]
  have xp (j : ℕ) (hj : j ≤ m) : 0 < x j :=
    Real.sin_pos_of_pos_of_lt_pi (tp j) (by linarith [tu j hj, Real.pi_pos])
  have inc (j : ℕ) (hj : j < m) : x j < x (j+1) := by
    apply Real.strictMonoOn_sin
    · constructor <;> linarith [tp j, tu j hj.le, Real.pi_pos]
    · constructor <;> linarith [tp (j+1), tu (j+1) (by omega), Real.pi_pos]
    · dsimp [θ]
      apply (div_lt_div_iff_of_pos_right hD).mpr
      push_cast
      linarith only [Real.pi_pos]
  have alt (j : ℕ) : Real.sin ((j:ℝ)*Real.pi + Real.pi/2) = (-1:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, show ((j:ℝ)+1)*Real.pi + Real.pi/2 =
        ((j:ℝ)*Real.pi + Real.pi/2) + Real.pi by ring, Real.sin_add_pi, ih, pow_succ]
      ring
  have extval (j : ℕ) : x j * (wave m).eval ((x j)^2) = (-1:ℝ)^j := by
    rw [show x j = Real.sin (θ j) from rfl, wave_sin]
    change Real.sin (D * ((((j:ℝ)+1/2)*Real.pi)/D)) = _
    rw [show D * ((((j:ℝ)+1/2)*Real.pi)/D) = (j:ℝ)*Real.pi + Real.pi/2 by
      field_simp [hD.ne'] <;> ring]
    exact alt j
  let r : ℝ[X] := C (2*D)*q - C (D+q.eval 0)*wave m
  have ev (u : ℝ) : r.eval u = 2*D*q.eval u - (D+q.eval 0)*(wave m).eval u := by
    simp [r]
  have hr₀ : 0 < r.eval 0 := by
    rw [ev, show (wave m).eval 0 = D from wave_zero m]
    nlinarith only [mul_pos hD (sub_pos.mpr hgt)]
  have pm (j : ℕ) : (-1:ℝ)^j = 1 ∨ (-1:ℝ)^j = -1 := by
    induction j with
    | zero => simp
    | succ j ih => rcases ih with h | h <;> norm_num [pow_succ,h]
  have signed (j : ℕ) (hj : j ≤ m) : (-1:ℝ)^j * r.eval ((x j)^2) < 0 := by
    have hx := xp j hj
    have hb' := abs_le.mp (hb _ hx.le (Real.sin_le_one _))
    have ee : x j * r.eval ((x j)^2) =
        2*D*(x j * q.eval ((x j)^2)) - (D+q.eval 0)*(-1:ℝ)^j := by
      rw [ev, ← extval j]
      ring
    rcases pm j with h | h
    · rw [h, one_mul]
      rw [h] at ee
      by_contra! bad
      nlinarith only [ee, mul_nonneg hx.le bad, hgt,
        mul_le_mul_of_nonneg_left hb'.2 (show 0 ≤ 2*D by positivity)]
    · rw [h, neg_one_mul, neg_lt_zero]
      rw [h] at ee
      by_contra! bad
      nlinarith only [ee, mul_nonpos_of_nonneg_of_nonpos hx.le bad, hgt,
        mul_le_mul_of_nonneg_left hb'.1 (show 0 ≤ 2*D by positivity)]
  let v : ℕ → ℝ := fun | 0 => 0 | j+1 => (x j)^2
  have step (j : ℕ) (hj : j < m+1) :
      v j < v (j+1) ∧ r.eval (v j) * r.eval (v (j+1)) < 0 := by
    cases j with
    | zero =>
      have hn : r.eval ((x 0)^2) < 0 := by simpa using signed 0 (Nat.zero_le m)
      exact ⟨pow_pos (xp 0 (Nat.zero_le _)) _, mul_neg_of_pos_of_neg hr₀ hn⟩
    | succ j =>
      have hj' : j < m := by omega
      change (x j)^2 < (x (j+1))^2 ∧ r.eval ((x j)^2)*r.eval ((x (j+1))^2) < 0
      constructor
      · nlinarith only [mul_self_lt_mul_self (xp j hj'.le).le (inc j hj')]
      · have hh := mul_pos_of_neg_of_neg (signed j hj'.le) (signed (j+1) (by omega))
        rw [pow_succ (-1 : ℝ) j] at hh
        rcases pm j with h | h <;> rw [h] at hh <;> nlinarith only [hh]
  have hne : r ≠ 0 := by rintro e; simp [e] at hr₀
  have hlow := oscillations r hne v (m+1) step
  have hup : r.natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le ((scale_deg _ _).trans hq)
      ((scale_deg _ _).trans (wave_deg m)))
  omega

theorem fourth_powers (m : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ m)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |t * q.eval (t^4)| ≤ 1) :
    (q.eval 0)^2 ≤ 4*(m:ℝ)+1 := by
  have hdeg : (q*q).natDegree ≤ 2*m := natDegree_mul_le.trans (by omega)
  have H := odd_origin (2*m) (q*q) hdeg (by
    intro s hs h₁
    let t := Real.sqrt s
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht₂ : t^2 = s := Real.sq_sqrt hs
    have htle : t ≤ 1 := by nlinarith
    have ht₄ : t^4 = s^2 := by rw [← ht₂]; ring
    have b := hb t ht htle
    rw [ht₄] at b
    have e : s*(q*q).eval (s^2) = (t*q.eval (s^2))^2 := by
      rw [eval_mul, mul_pow, ht₂]
      ring
    rw [e, abs_of_nonneg (sq_nonneg _)]
    have hh := mul_self_le_mul_self (abs_nonneg _) b
    simpa [← sq, sq_abs] using hh)
  simp only [eval_mul, Nat.cast_mul, Nat.cast_ofNat] at H
  nlinarith only [H]

private noncomputable def profile {n : ℕ} (c : Finset (Fin n) → ℝ) (t : ℝ) :=
  ∑ s : Finset (Fin n), c s * t^s.card

private noncomputable def oddProfile {n : ℕ} (c : Finset (Fin n) → ℝ) (t : ℝ) :=
  (profile c t - profile c (-t))/2

private theorem diag_mean {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    profile (fourierCoeff f) t = average (fun x => f x * ∏ i, (1+t*sign (x i))) := by
  classical
  have ex (x : Cube (Fin n)) :
      ∏ i, (1+t*sign (x i)) = ∑ s : Finset (Fin n), t^s.card * character s x := by
    have h : ∏ i, (1+t*sign (x i)) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ s, (t*sign (x i)) :=
      Finset.prod_one_add _
    have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
    simpa only [hu, Finset.prod_mul_distrib, Finset.prod_const, character] using h
  simp_rw [ex, Finset.mul_sum]
  rw [cut_avg_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average, average, mul_assoc,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem diag_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t : ℝ) (ht : |t| ≤ 1) : |profile (fourierCoeff f) t| ≤ 1 := by
  classical
  let g (x : Cube (Fin n)) := ∏ i, (1+t*sign (x i))
  have hg (x : Cube (Fin n)) : 0 ≤ g x := by
    apply Finset.prod_nonneg
    intro i _
    rcases abs_le.mp ht with ⟨h₁,h₂⟩
    cases h : x i <;> simp [sign] <;> linarith
  have hconst : (fun _ : Cube (Fin n) => (1:ℝ)) = character ∅ := by
    funext x; simp [character]
  have norm : average g = 1 := by
    have h := diag_mean (fun _ : Cube (Fin n) => (1:ℝ)) t
    simp only [one_mul] at h
    change profile (fourierCoeff (fun _ : Cube (Fin n) => (1:ℝ))) t = average g at h
    rw [← h, hconst]
    simp [profile, pack_coeff_ch, ite_mul]
  rw [diag_mean]
  change |average (fun x => f x * g x)| ≤ 1
  rw [← norm]
  have pair (x : Cube (Fin n)) : -(g x) ≤ f x*g x ∧ f x*g x ≤ g x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> linarith [hg x]
  apply abs_le.mpr
  unfold average
  constructor
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => (pair x).1)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => (pair x).2)) (by positivity)

private theorem quarter_core {n : ℕ} (d : ℕ) (c : Finset (Fin n) → ℝ)
    (bound : ∀ s, c s ≠ 0 → s.card ≤ d)
    (hclass : ∀ s, Odd s.card → c s ≠ 0 → s.card % 4 = 1)
    (hb : ∀ t, 0 ≤ t → t ≤ 1 → |oddProfile c t| ≤ 1) :
    |∑ i : Fin n, c {i}| ≤ Real.sqrt d := by
  classical
  by_cases hd : d = 0
  · have hz (i : Fin n) : c {i} = 0 := by
      by_contra h
      have H := bound {i} h
      simp [hd] at H
    simp [hz,hd]
  let m := (d-1)/4
  let U := (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card % 4 = 1 ∧ c s ≠ 0)
  let q : ℝ[X] := ∑ s ∈ U, C (c s) * X^(s.card/4)
  have dg (V : Finset (Finset (Fin n))) (hV : V ⊆ U) :
      (∑ s ∈ V, C (c s) * X^(s.card/4) : ℝ[X]).natDegree ≤ m := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert a V ha ih =>
      rw [Finset.sum_insert ha]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · obtain ⟨hr,hn⟩ := (Finset.mem_filter.mp (hV (Finset.mem_insert_self _ _))).2
        have := bound a hn
        apply (scale_deg _ _).trans
        rw [natDegree_X_pow]
        dsimp [m]
        omega
      · exact ih ((Finset.subset_insert _ _).trans hV)
  have eqv (u : ℝ) : q.eval u = ∑ s ∈ U, c s * u^(s.card/4) := by
    have aux (V : Finset (Finset (Fin n))) :
        (∑ s ∈ V, C (c s) * X^(s.card/4) : ℝ[X]).eval u =
          ∑ s ∈ V, c s * u^(s.card/4) := by
      induction V using Finset.induction_on with
      | empty => simp
      | @insert s V hs ih =>
        simp only [Finset.sum_insert hs, eval_add, eval_mul, eval_C, eval_pow, eval_X, ih]
    exact aux U
  have radial (t : ℝ) : t*q.eval (t^4) = oddProfile c t := by
    rw [eqv, Finset.mul_sum]
    dsimp only [U, oddProfile, profile]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · simp [hz]
    rcases Nat.even_or_odd s.card with he | ho
    · have hn : s.card % 4 ≠ 1 := by obtain ⟨v,hv⟩ := he; omega
      simp [hn, he.neg_pow]
    · have hr := hclass s ho hz
      have ep : t^s.card = (t^4)^(s.card/4)*t := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [if_pos (show s.card % 4 = 1 ∧ c s ≠ 0 from ⟨hr,hz⟩), ho.neg_pow, ep]
      ring
  have q₀ : q.eval 0 = ∑ i : Fin n, c {i} := by
    rw [eqv]
    dsimp only [U]
    rw [Finset.sum_filter]
    have term (s : Finset (Fin n)) :
        (if s.card%4 = 1 ∧ c s ≠ 0 then c s * (0:ℝ)^(s.card/4) else 0) =
          ∑ i : Fin n, if {i} = s then c {i} else 0 := by
      by_cases h : s.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
        by_cases e : c {i} = 0 <;> simp [e]
      · have hh (i : Fin n) : ({i} : Finset (Fin n)) ≠ s := by
          intro e; exact h (e ▸ Finset.card_singleton i)
        simp only [hh, ite_false, Finset.sum_const_zero]
        split_ifs with hc
        · have := hc.1
          have hp : s.card/4 ≠ 0 := by omega
          simp [zero_pow hp]
        · rfl
    simp_rw [term]
    rw [Finset.sum_comm]
    simp
  have H := fourth_powers m q (dg U (Finset.Subset.refl _)) (by
    intro t ht ht'
    rw [radial]
    exact hb t ht ht')
  rw [q₀] at H
  have hm : 4*m+1 ≤ d := by dsimp [m]; omega
  have hmr : 4*(m:ℝ)+1 ≤ (d:ℝ) := by exact_mod_cast hm
  by_contra! h
  have bad : (d:ℝ) < (∑ i : Fin n, c {i})^2 := by
    simpa only [← sq, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs] using
      mul_self_lt_mul_self (Real.sqrt_nonneg _) h
  linarith only [H, hmr, bad]

private theorem odd_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |oddProfile (fourierCoeff f) t| ≤ 1 := by
  have h₁ := abs_le.mp (diag_bound f hf t (by rwa [abs_of_nonneg ht]))
  have h₂ := abs_le.mp (diag_bound f hf (-t) (by rwa [abs_neg, abs_of_nonneg ht]))
  unfold oddProfile
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem quarter_spectrum {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hclass : ∀ s : Finset (Fin n), Odd s.card → fourierCoeff f s ≠ 0 → s.card % 4 = 1) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  exact (le_abs_self _).trans (quarter_core (fourierDegree f) (fourierCoeff f)
    (fun s h => Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) hclass (odd_bound f hf))

private theorem exception_core {n : ℕ} (d : ℕ) (E : Finset ℕ) :
    (∀ k ∈ E, 3 ≤ k) → ∀ c : Finset (Fin n) → ℝ,
      (∀ s, c s ≠ 0 → s.card ≤ d) →
      (∀ s, Odd s.card → c s ≠ 0 → s.card % 4 = 1 ∨ s.card ∈ E) →
      (∀ t, 0 ≤ t → t ≤ 1 → |oddProfile c t| ≤ 1) →
      |∑ i : Fin n, c {i}| ≤ (3:ℝ)^E.card * Real.sqrt d := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro _ c hd hc hb
    simpa using quarter_core d c hd (fun s ho hn => by simpa using hc s ho hn) hb
  | @insert k E hk ih =>
    intro hE c hd hc hb
    have hk₃ := hE k (Finset.mem_insert_self _ _)
    let ρ : ℝ := 1/2
    let u := ρ^k
    have hr : 0 ≤ ρ := by norm_num [ρ]
    have hu : 0 ≤ u := pow_nonneg hr _
    have den : 0 < 1+u := by linarith
    have dec (j : ℕ) : ρ^(3+j) ≤ 1/8 := by
      induction j with
      | zero => norm_num [ρ]
      | succ j ih' =>
        calc
          ρ^(3+(j+1)) = ρ^(3+j)*ρ := pow_succ _ _
          _ ≤ (1/8)*ρ := mul_le_mul_of_nonneg_right ih' hr
          _ ≤ 1/8 := by norm_num [ρ]
    have hu' : u ≤ 1/8 := by
      simpa only [show 3+(k-3) = k by omega] using dec (k-3)
    let c' (s : Finset (Fin n)) := ((ρ^s.card-u)*c s)/(1+u)
    have nz (s : Finset (Fin n)) (hn : c' s ≠ 0) : c s ≠ 0 := by
      intro e
      exact hn (by simp [c',e])
    have cls (s : Finset (Fin n)) (ho : Odd s.card) (hn : c' s ≠ 0) :
        s.card % 4 = 1 ∨ s.card ∈ E := by
      rcases hc s ho (nz s hn) with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.mp h with e | e
        · exact (hn (by simp [c',e,u])).elim
        · exact Or.inr e
    have pr (t : ℝ) : profile c' t = (profile c (ρ*t) - u*profile c t)/(1+u) := by
      unfold profile
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [c']
      rw [mul_pow]
      ring
    have od (t : ℝ) :
        oddProfile c' t = (oddProfile c (ρ*t) - u*oddProfile c t)/(1+u) := by
      simp only [oddProfile, pr, mul_neg]
      ring
    have b' (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |oddProfile c' t| ≤ 1 := by
      have a := abs_le.mp (hb (ρ*t) (mul_nonneg hr ht) (by dsimp only [ρ]; linarith))
      have b := abs_le.mp (hb t ht ht')
      have lo := mul_le_mul_of_nonneg_left b.1 hu
      have hi := mul_le_mul_of_nonneg_left b.2 hu
      rw [od, abs_div, abs_of_pos den, div_le_iff₀ den]
      exact abs_le.mpr ⟨by linarith only [a.1,hi], by linarith only [a.2,lo]⟩
    have H := ih (fun j hj => hE j (Finset.mem_insert_of_mem hj)) c'
      (fun s hn => hd s (nz s hn)) cls b'
    let v := (ρ-u)/(1+u)
    have hv : (1:ℝ)/3 ≤ v := by
      apply (le_div_iff₀ den).mpr
      dsimp only [ρ]
      linarith only [hu']
    have hv₀ : 0 ≤ v := by linarith
    have one (i : Fin n) : c' {i} = v * c {i} := by
      simp only [c', v, Finset.card_singleton, pow_one]
      ring
    simp only [one, ← Finset.mul_sum, abs_mul, abs_of_nonneg hv₀] at H
    have pay := mul_le_mul_of_nonneg_right hv (abs_nonneg (∑ i : Fin n, c {i}))
    rw [Finset.card_insert_of_notMem hk, pow_succ]
    nlinarith only [H,pay]

/-- Even levels cost nothing. Each distinct exceptional odd level can be
removed from the bounded diagonal by a dilation, losing at most a factor three. -/
theorem exceptional_levels_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (E : Finset ℕ) (hE : ∀ k ∈ E, 3 ≤ k)
    (hc : ∀ s : Finset (Fin n), Odd s.card → fourierCoeff f s ≠ 0 →
      s.card % 4 = 1 ∨ s.card ∈ E) :
    |singletonSum f| ≤ (3:ℝ)^E.card * Real.sqrt (fourierDegree f) := by
  classical
  exact exception_core (fourierDegree f) E hE (fourierCoeff f)
    (fun s h => Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) hc (odd_bound f hf)

end CrossBernstein
```
