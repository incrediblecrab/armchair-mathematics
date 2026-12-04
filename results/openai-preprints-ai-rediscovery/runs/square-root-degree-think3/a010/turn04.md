```lean
namespace QuarterStride

open Polynomial

private theorem diagonal {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    (∑ s : Finset (Fin n), fourierCoeff f s * t^s.card) =
      average (fun x => f x * ∏ i, (1 + t*sign (x i))) := by
  classical
  have ex (x : Cube (Fin n)) :
      (∏ i, (1+t*sign (x i))) = ∑ s : Finset (Fin n), t^s.card * character s x := by
    rw [Finset.prod_one_add]
    simp [Finset.prod_mul_distrib, character]
  calc
    _ = ∑ s : Finset (Fin n), average (fun x => t^s.card * (f x * character s x)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
      ring
    _ = _ := by
      rw [← cut_avg_sum Finset.univ (fun (s : Finset (Fin n)) x => t^s.card * (f x * character s x))]
      apply congrArg average
      funext x
      rw [ex, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring

private theorem diagonal_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t : ℝ) (ht : |t| ≤ 1) : |∑ s : Finset (Fin n), fourierCoeff f s * t^s.card| ≤ 1 := by
  classical
  let K (x : Cube (Fin n)) := ∏ i, (1+t*sign (x i))
  have hk (x : Cube (Fin n)) : 0 ≤ K x := by
    apply Finset.prod_nonneg
    intro i _
    rcases abs_le.mp ht with ⟨hl, hu⟩
    cases hx : x i <;> simp [sign] <;> linarith
  have mass : average K = 1 := by
    have he := (diagonal (character (∅ : Finset (Fin n))) t).symm
    simp_rw [pack_coeff_ch] at he
    simpa [K, character, ite_mul] using he
  have mono {g v : Cube (Fin n) → ℝ} (h : ∀ x, g x ≤ v x) : average g ≤ average v := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
  have both (x : Cube (Fin n)) : -(K x) ≤ f x*K x ∧ f x*K x ≤ K x := by
    rcases hf x with e | e <;> rw [e] <;> constructor <;> linarith [hk x]
  have hl := mono fun x => (both x).1
  have hu := mono fun x => (both x).2
  have hn : average (fun x => -K x) = -average K := by simp [average, Finset.sum_neg_distrib]
  rw [hn, mass] at hl
  rw [mass] at hu
  rw [diagonal]
  exact abs_le.mpr ⟨hl,hu⟩

private theorem single_layer {n : ℕ} (f : Cube (Fin n) → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = 1), fourierCoeff f s) =
      singletonSum f := by
  classical
  unfold singletonSum
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset (Fin n)))
  · intro i _; simp
  · intro i _ j _ h; simpa using h
  · intro s hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

private theorem deg_sum_terms {ι : Type*} (V : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (m : ℕ) (hk : ∀ i ∈ V, k i ≤ m) :
    (∑ i ∈ V, (C (a i) * X^k i : ℝ[X])).natDegree ≤ m := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · calc
        _ ≤ (C (a i)).natDegree + (X^(k i) : ℝ[X]).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ m := by simpa using hk i (Finset.mem_insert_self _ _)
    · exact ih (fun j hj => hk j (Finset.mem_insert_of_mem hj))

private theorem eval_terms {ι : Type*} (V : Finset ι) (a : ι → ℝ) (k : ι → ℕ) (x : ℝ) :
    (∑ s ∈ V, (C (a s)*X^(k s) : ℝ[X])).eval x = ∑ s ∈ V, a s*x^(k s) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih => simp [Finset.sum_insert hi, Polynomial.eval_add, ih]

theorem quarter_stride_transform {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : 0 < fourierDegree f)
    (hs : ∀ s : Finset (Fin n), Odd s.card → fourierCoeff f s ≠ 0 → s.card % 4 = 1) :
    ∃ (k : ℕ) (p : ℝ[X]), 2*k+1 ≤ fourierDegree f ∧ p.natDegree ≤ k ∧
      p.eval 0 = (singletonSum f)^2 ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, |t*p.eval (t^2)| ≤ 1 := by
  classical
  let V := Finset.univ.filter (fun s : Finset (Fin n) =>
    Odd s.card ∧ fourierCoeff f s ≠ 0)
  let m := (fourierDegree f - 1) / 4
  let a := fun s : Finset (Fin n) => fourierCoeff f s
  let q : ℝ[X] := ∑ s ∈ V, C (a s) * X^(s.card/4)
  have data {s : Finset (Fin n)} (h : s ∈ V) :
      s.card = 4*(s.card/4)+1 ∧ s.card ≤ fourierDegree f := by
    obtain ⟨ho,hn⟩ := (Finset.mem_filter.mp h).2
    have hm := hs s ho hn
    exact ⟨by omega, Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)⟩
  have deg : q.natDegree ≤ m := by
    apply deg_sum_terms
    intro s hv
    obtain ⟨h₁,h₂⟩ := data hv
    dsimp [m]
    omega
  have ev (x : ℝ) : q.eval x = ∑ s ∈ V, a s*x^(s.card/4) :=
    eval_terms V a (fun s => s.card/4) x
  have q0 : q.eval 0 = singletonSum f := by
    rw [ev, ← single_layer]
    dsimp only [V]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : s.card = 1
    · by_cases hn : fourierCoeff f s = 0 <;> simp [he, hn, a]
    · by_cases h : Odd s.card ∧ fourierCoeff f s ≠ 0
      · have hm := hs s h.1 h.2
        have hn : s.card / 4 ≠ 0 := by omega
        simp [h, he, hn]
      · simp [h, he]
  have odd_eq (x : ℝ) :
      2*(x*q.eval (x^4)) =
        (∑ s : Finset (Fin n), fourierCoeff f s*x^s.card) -
          ∑ s : Finset (Fin n), fourierCoeff f s*(-x)^s.card := by
    rw [ev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    dsimp only [V]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    rcases Nat.even_or_odd s.card with he | ho
    · have hn : ¬ Odd s.card := by
        rintro ⟨j,hj⟩
        obtain ⟨k,hk⟩ := he
        omega
      simp [hn,he.neg_pow]
    · by_cases hn : fourierCoeff f s = 0
      · simp [hn]
      · rw [if_pos ⟨ho,hn⟩, ho.neg_pow, ← pow_mul]
        have eqpow : x^s.card = x^(4*(s.card/4))*x := by
          calc
            x^s.card = x^(4*(s.card/4)+1) :=
              congrArg (x^·) (data (Finset.mem_filter.mpr ⟨Finset.mem_univ s,ho,hn⟩)).1
            _ = _ := pow_succ _ _
        rw [eqpow]
        dsimp [a]
        ring
  have cap (x : ℝ) (hx : |x| ≤ 1) : |x*q.eval (x^4)| ≤ 1 := by
    have hp := abs_le.mp (diagonal_bound f hf x hx)
    have hm := abs_le.mp (diagonal_bound f hf (-x) (by simpa using hx))
    have e := odd_eq x
    exact abs_le.mpr ⟨by linarith only [e,hp.1,hm.2], by linarith only [e,hp.2,hm.1]⟩
  refine ⟨2*m,q*q,by dsimp [m]; omega,
    Polynomial.natDegree_mul_le.trans (by omega),by simp [q0,pow_two],?_⟩
  intro t ht
  let x := Real.sqrt t
  have hx : x^2 = t := Real.sq_sqrt ht.1
  have h0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg h0]
    nlinarith only [hx,ht.2,sq_nonneg (x-1)]
  have he : x^4 = t^2 := by rw [← hx]; ring
  have hu := pow_le_pow_left₀ (abs_nonneg _) (cap x hx1) 2
  rw [sq_abs, he, mul_pow, hx] at hu
  rw [Polynomial.eval_mul, abs_of_nonneg (mul_nonneg ht.1 (mul_self_nonneg _))]
  simpa only [pow_two, one_mul] using hu

private noncomputable def linP (a : ℝ) : ℝ[X] := C a - C 4 * X

private theorem lin_eval (a x : ℝ) : (linP a).eval x = a-4*x := by simp [linP]

private theorem lin_deg (a : ℝ) : (linP a).natDegree ≤ 1 := by
  unfold linP
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)

private noncomputable def wave : ℕ → ℝ[X]
  | 0 => 1
  | 1 => linP 3
  | k+2 => linP 2 * wave (k+1) - wave k

private theorem wave_deg : ∀ k, (wave k).natDegree ≤ k
  | 0 => by simp [wave]
  | 1 => lin_deg 3
  | k+2 => by
    change (linP 2 * wave (k+1) - wave k).natDegree ≤ k+2
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := lin_deg 2
        have := wave_deg (k+1)
        omega)
    · exact (wave_deg k).trans (by omega)

private theorem wave_zero : ∀ k, (wave k).eval 0 = 2*(k:ℝ)+1
  | 0 => by simp [wave]
  | 1 => by norm_num [wave,lin_eval]
  | k+2 => by
    change (linP 2 * wave (k+1) - wave k).eval 0 = _
    rw [Polynomial.eval_sub, Polynomial.eval_mul, lin_eval, wave_zero (k+1), wave_zero k]
    push_cast
    ring

private theorem wave_sin : ∀ (k : ℕ) (x : ℝ),
    Real.sin x * (wave k).eval ((Real.sin x)^2) = Real.sin ((2*(k:ℝ)+1)*x)
  | 0,x => by simp [wave]
  | 1,x => by
    change Real.sin x * (linP 3).eval _ = _
    rw [lin_eval, show (2*((1:ℕ):ℝ)+1)*x = (x+x)+x by push_cast; ring]
    simp only [Real.sin_add,Real.cos_add]
    linear_combination (-3 * Real.sin x) * Real.sin_sq_add_cos_sq x
  | k+2,x => by
    let A := (2*((k+1:ℕ):ℝ)+1)*x
    have e₀ : A-(x+x) = (2*(k:ℝ)+1)*x := by dsimp [A]; push_cast; ring
    have e₂ : (2*((k+2:ℕ):ℝ)+1)*x = A+(x+x) := by dsimp [A]; push_cast; ring
    have trig : Real.sin (A+(x+x)) + Real.sin (A-(x+x)) =
        (2-4*(Real.sin x)^2)*Real.sin A := by
      rw [Real.sin_add A _, Real.sin_sub A _, Real.cos_add x x]
      linear_combination (2 * Real.sin A) * Real.sin_sq_add_cos_sq x
    rw [e₀] at trig
    have h₁ := wave_sin (k+1) x
    change _ = Real.sin A at h₁
    change Real.sin x * (linP 2 * wave (k+1) - wave k).eval _ = _
    rw [Polynomial.eval_sub, Polynomial.eval_mul, lin_eval, e₂]
    linear_combination (2-4*(Real.sin x)^2)*h₁ - wave_sin k x - trig

private theorem peaks (j : ℕ) :
    Real.sin ((2*(j:ℝ)+1)*Real.pi/2) = (-1:ℝ)^j := by
  induction j with
  | zero => simp [Real.sin_pi_div_two]
  | succ j ih =>
    rw [show (2*((j+1:ℕ):ℝ)+1)*Real.pi/2 =
      (2*(j:ℝ)+1)*Real.pi/2 + Real.pi by push_cast; ring]
    simp [Real.sin_add,ih,pow_succ]

private theorem no_alternation (v : ℝ[X]) (k : ℕ) (z : ℕ → ℝ)
    (hd : v.natDegree ≤ k) (hv0 : v.eval 0 = 0) (h0 : 0 < z 0)
    (inc : ∀ j < k, z j < z (j+1))
    (alt : ∀ j ≤ k, 0 < (-1:ℝ)^j * v.eval (z j)) : False := by
  classical
  have hv : v ≠ 0 := by
    intro he
    have := alt 0 (Nat.zero_le _)
    simp [he] at this
  have memroot (x : ℝ) (hx : v.eval x = 0) : x ∈ v.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hv).mpr hx)
  let R (j : ℕ) := v.roots.toFinset.filter (fun x => x < z j)
  have count (j : ℕ) (hj : j ≤ k) : j+1 ≤ (R j).card := by
    induction j with
    | zero =>
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨memroot 0 hv0,h0⟩⟩
    | succ j ih =>
      have hj' : j < k := hj
      have hh := ih hj'.le
      let g (x : ℝ) := -((-1:ℝ)^j * v.eval x)
      have gc : Continuous g := continuous_neg.comp (continuous_const.mul v.continuous)
      have hL : g (z j) < 0 := by dsimp [g]; linarith only [alt j hj'.le]
      have hR : 0 < g (z (j+1)) := by simpa [g,pow_succ] using alt (j+1) hj
      have hz : (0:ℝ) ∈ g '' Set.Icc (z j) (z (j+1)) :=
        intermediate_value_Icc (inc j hj').le gc.continuousOn ⟨hL.le,hR.le⟩
      obtain ⟨x,hx,he⟩ := hz
      have hxL : z j < x := lt_of_le_of_ne hx.1 (by
        intro e
        rw [← e] at he
        linarith)
      have hxR : x < z (j+1) := lt_of_le_of_ne hx.2 (by
        intro e
        rw [e] at he
        linarith)
      have hroot : v.eval x = 0 := by
        change -((-1:ℝ)^j * v.eval x) = 0 at he
        simpa using (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left
          (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
      have hnot : x ∉ R j := fun hm => (not_lt_of_ge hxL.le) (Finset.mem_filter.mp hm).2
      have sub : insert x (R j) ⊆ R (j+1) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_filter.mpr ⟨memroot _ hroot,hxR⟩
        · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨h₁,h₂.trans (inc j hj')⟩
      have hcard := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
  have h := count k le_rfl
  have h₁ : (R k).card ≤ v.roots.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h₂ : v.roots.toFinset.card ≤ v.roots.card := Multiset.toFinset_card_le _
  have h₃ : v.roots.card ≤ v.natDegree := Polynomial.card_roots' _
  omega

/-- Bernstein's center inequality for an odd polynomial written `t*p(t²)`. -/
theorem center_bound (p : ℝ[X]) (k : ℕ) (deg : p.natDegree ≤ k)
    (cap : ∀ t ∈ Set.Icc (0:ℝ) 1, |t*p.eval (t^2)| ≤ 1) :
    p.eval 0 ≤ 2*(k:ℝ)+1 := by
  by_contra! hp
  let d : ℝ := 2*(k:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hp' : d < p.eval 0 := hp
  let θ (j : ℕ) := (2*(j:ℝ)+1)*Real.pi/(2*d)
  let z (j : ℕ) := Real.sin (θ j)^2
  have a0 (j : ℕ) : 0 < θ j := by dsimp only [θ]; positivity
  have a1 (j : ℕ) (hj : j ≤ k) : θ j ≤ Real.pi/2 := by
    dsimp only [θ]
    apply (div_le_iff₀ (show 0 < 2*d by positivity)).mpr
    have hjr : (j:ℝ) ≤ k := by exact_mod_cast hj
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_right hjr Real.pi_pos.le]
  have sp (j : ℕ) (hj : j ≤ k) : 0 < Real.sin (θ j) :=
    Real.sin_pos_of_pos_of_lt_pi (a0 _) (by linarith only [a1 j hj,Real.pi_pos])
  have inc (j : ℕ) (hj : j < k) : z j < z (j+1) := by
    have an : θ j < θ (j+1) := by
      dsimp only [θ]
      apply (div_lt_div_iff_of_pos_right (show 0 < 2*d by positivity)).mpr
      push_cast
      linarith only [Real.pi_pos]
    have sn : Real.sin (θ j) < Real.sin (θ (j+1)) := by
      apply Real.strictMonoOn_sin _ _ an
      · exact ⟨by linarith only [a0 j, Real.pi_pos], a1 j hj.le⟩
      · exact ⟨by linarith only [a0 (j+1), Real.pi_pos], a1 (j+1) hj⟩
    dsimp only [z]
    nlinarith only [mul_pos (sub_pos.mpr sn) (add_pos (sp (j+1) hj) (sp j hj.le))]
  let v : ℝ[X] := C (p.eval 0) * wave k - C d * p
  have vd : v.natDegree ≤ k := by
    dsimp only [v]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by simpa using wave_deg k)
    · exact Polynomial.natDegree_mul_le.trans (by simpa using deg)
  have v0 : v.eval 0 = 0 := by simp [v,wave_zero,d,mul_comm]
  apply no_alternation v k z vd v0 (sq_pos_of_pos (sp 0 (Nat.zero_le _))) inc
  intro j hj
  let t := Real.sin (θ j)
  let σ : ℝ := (-1:ℝ)^j
  have ht : 0 < t := sp j hj
  have s2 : σ*σ = 1 := by dsimp [σ]; rw [← mul_pow]; norm_num
  have arg : d*θ j = (2*(j:ℝ)+1)*Real.pi/2 := by
    dsimp only [θ]
    field_simp [hd.ne'] <;> ring
  have wval : t*(wave k).eval (z j) = σ := by
    calc
      _ = Real.sin (d * θ j) := wave_sin k (θ j)
      _ = σ := by rw [arg]; exact peaks j
  have uc : |t*p.eval (z j)| ≤ 1 :=
    cap t ⟨ht.le,Real.sin_le_one _⟩
  have u : σ*(t*p.eval (z j)) ≤ 1 := calc
    _ ≤ |σ*(t*p.eval (z j))| := le_abs_self _
    _ = |t*p.eval (z j)| := by rw [abs_mul]; simp [σ,abs_pow]
    _ ≤ 1 := uc
  have eqn : t*(σ*v.eval (z j)) =
      p.eval 0 - d*(σ*(t*p.eval (z j))) := by
    simp only [v,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
    linear_combination (p.eval 0 * σ)*wval + p.eval 0*s2
  change 0 < σ*v.eval (z j)
  by_contra! hn
  have hnon := mul_nonpos_of_nonneg_of_nonpos ht.le hn
  have hle := mul_le_mul_of_nonneg_left u hd.le
  linarith only [eqn,hnon,hle,hp']

theorem quarter_stride_sharp {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hs : ∀ s : Finset (Fin n), Odd s.card → fourierCoeff f s ≠ 0 → s.card % 4 = 1) :
    |singletonSum f| ≤ Real.sqrt (fourierDegree f) := by
  classical
  by_cases hd : 0 < fourierDegree f
  · obtain ⟨k,p,hk,hdeg,h0,hcap⟩ := quarter_stride_transform f hf hd hs
    have h := center_bound p k hdeg hcap
    rw [h0] at h
    have hk' : 2*(k:ℝ)+1 ≤ (fourierDegree f:ℝ) := by exact_mod_cast hk
    have hsq := h.trans hk'
    by_contra! he
    have hlt := mul_self_lt_mul_self (Real.sqrt_nonneg _) he
    have : (fourierDegree f:ℝ) < (singletonSum f)^2 := by
      simpa only [← pow_two,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _)] using hlt
    exact (not_lt_of_ge hsq) this
  · have hz (i : Fin n) : fourierCoeff f {i} = 0 := by
      by_contra hn
      have h : ({i} : Finset (Fin n)).card ≤ fourierDegree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      simp only [Finset.card_singleton] at h
      omega
    simp [singletonSum,hz,Real.sqrt_nonneg]

end QuarterStride
```
