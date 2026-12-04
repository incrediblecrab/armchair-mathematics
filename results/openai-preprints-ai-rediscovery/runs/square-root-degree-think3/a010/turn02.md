```lean
namespace SparseOddLayers

private def D (b i j : ℕ) : ℝ := (b : ℝ)*i + (b : ℝ)*j + 1

private theorem Dpos (b i j : ℕ) : 0 < D b i j := by
  unfold D
  positivity

private noncomputable def w (b k i : ℕ) : ℝ :=
  (b : ℝ)*((k : ℝ)-i) / D b i k

private noncomputable def E (U : Finset ℕ) (b : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U, u i * u j / D b i j

private theorem peel (U : Finset ℕ) (b k : ℕ) (u : ℕ → ℝ) :
    E U b (fun i => u i * w b k i) ≤ E U b u := by
  let t (i : ℕ) := u i / D b i k
  have row (i j : ℕ) :
      u i*u j/D b i j - (u i*w b k i)*(u j*w b k j)/D b i j =
        D b k k * (t i*t j) := by
    dsimp only [t, w]
    field_simp [(Dpos b i j).ne', (Dpos b i k).ne', (Dpos b j k).ne']
    <;> unfold D <;> ring
  have he : E U b u - E U b (fun i => u i*w b k i) =
      D b k k * (∑ i ∈ U, t i)^2 := by
    calc
      _ = ∑ i ∈ U, ∑ j ∈ U, D b k k * (t i*t j) := by
        simp only [E, ← Finset.sum_sub_distrib, row]
      _ = _ := by
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
  have hn := mul_nonneg (Dpos b k k).le (sq_nonneg (∑ i ∈ U, t i))
  linarith only [he, hn]

private theorem isolate (b : ℕ) (A : Finset ℕ) :
    ∀ u : ℕ → ℝ, 1 ∉ A →
      (u 1 * ∏ k ∈ A, w b k 1)^2 / D b 1 1 ≤ E (insert 1 A) b u := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro u _
    simp [E, pow_two]
  | @insert k A hk ih =>
    intro u h1
    have hk1 : k ≠ 1 := by rintro rfl; exact h1 (Finset.mem_insert_self _ _)
    have ha : 1 ∉ A := fun h => h1 (Finset.mem_insert_of_mem h)
    have hk' : k ∉ insert 1 A := by simp [hk, hk1]
    let v (i : ℕ) := u i * w b k i
    have hv : v k = 0 := by simp [v, w]
    have h := peel (insert k (insert 1 A)) b k u
    change E (insert k (insert 1 A)) b v ≤ _ at h
    have pad : E (insert k (insert 1 A)) b v = E (insert 1 A) b v := by
      simp [E, Finset.sum_insert hk', hv]
    rw [pad] at h
    calc
      _ = (v 1 * ∏ j ∈ A, w b j 1)^2 / D b 1 1 := by
        rw [Finset.prod_insert hk]
        dsimp only [v]
        ring
      _ ≤ E (insert 1 A) b v := ih v ha
      _ ≤ E (insert k (insert 1 A)) b u := h
      _ = _ := by rw [Finset.insert_comm k 1]

private theorem sumCont (U : Finset ℕ) (v : ℕ → ℝ → ℝ)
    (h : ∀ i, Continuous (v i)) : Continuous (fun t => ∑ i ∈ U, v i t) := by
  induction U using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | @insert i U hi ih =>
    simp only [Finset.sum_insert hi]
    first
    | exact (h i).add ih
    | exact continuous_add.comp ((h i).prodMk ih)
    | fun_prop (disch := first | assumption | apply h)

private theorem sumInt (U : Finset ℕ) (v : ℕ → ℝ → ℝ)
    (h : ∀ i, Continuous (v i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ U, v i t) = ∑ i ∈ U, ∫ t in (0:ℝ)..1, v i t := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((h i).intervalIntegrable _ _)
      ((sumCont U v h).intervalIntegrable _ _), ih]

private theorem energy_bound (U : Finset ℕ) (b : ℕ) (u : ℕ → ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |∑ i ∈ U, u i*t^(b*i)| ≤ 1) :
    E U b u ≤ 1 := by
  let F (i j : ℕ) (t : ℝ) := (u i*u j)*t^(b*i+b*j)
  have cont (i j : ℕ) : Continuous (F i j) := by dsimp [F]; fun_prop
  have intF (i j : ℕ) : (∫ t in (0:ℝ)..1, F i j t) = u i*u j/D b i j := by
    unfold F
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [D, div_eq_mul_inv]
  have point (t : ℝ) : (∑ i ∈ U, u i*t^(b*i))^2 = ∑ i ∈ U, ∑ j ∈ U, F i j t := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [F]; rw [pow_add]; ring
  have eqn : (∫ t in (0:ℝ)..1, (∑ i ∈ U, u i*t^(b*i))^2) = E U b u := by
    simp_rw [point]
    rw [sumInt U (fun i t => ∑ j ∈ U, F i j t) (fun i => sumCont U _ (cont i))]
    unfold E
    apply Finset.sum_congr rfl
    intro i _
    rw [sumInt U (F i) (cont i)]
    exact Finset.sum_congr rfl fun j _ => intF i j
  rw [← eqn]
  calc
    _ ≤ ∫ _t in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact ((sumCont U (fun i t => u i*t^(b*i)) (fun i => by fun_prop)).pow 2).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · intro t ht
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
    _ = 1 := by simp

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
    cases hx : x i <;> simp [sign, hx] <;> linarith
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

private noncomputable def layer {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = j), fourierCoeff f s

private theorem layer_one {n : ℕ} (f : Cube (Fin n) → ℝ) : layer f 1 = singletonSum f := by
  classical
  unfold layer singletonSum
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset (Fin n)))
  · intro i _; simp
  · intro i _ j _ h; simpa using h
  · intro s hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

theorem odd_layer_product_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (A : Finset ℕ) (hA : ∀ j ∈ A, 3 ≤ j ∧ Odd j)
    (cover : ∀ s : Finset (Fin n), Odd s.card → s.card ≠ 1 →
      fourierCoeff f s ≠ 0 → s.card ∈ A) (b : ℕ) :
    (singletonSum f * ∏ j ∈ A,
      ((b : ℝ)*((j : ℝ)-1) / ((b : ℝ)+(b : ℝ)*j+1)))^2 ≤ 2*(b : ℝ)+1 := by
  classical
  let U := insert 1 A
  have h1 : 1 ∉ A := fun h => by have := (hA 1 h).1; omega
  have oddU {j : ℕ} (h : j ∈ U) : Odd j := by
    rcases Finset.mem_insert.mp h with rfl | ha
    · decide
    · exact (hA _ ha).2
  have group (t : ℝ) : (∑ j ∈ U, layer f j*t^j) =
      ∑ s : Finset (Fin n), if s.card ∈ U then fourierCoeff f s*t^s.card else 0 := by
    simp only [layer, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.card ∈ U <;> simp [h]
  have oddpart (t : ℝ) : 2*(∑ j ∈ U, layer f j*t^j) =
      (∑ s : Finset (Fin n), fourierCoeff f s*t^s.card) -
      ∑ s : Finset (Fin n), fourierCoeff f s*(-t)^s.card := by
    rw [group, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases Nat.even_or_odd s.card with he | ho
    · have hn : s.card ∉ U := by
        intro hu
        obtain ⟨a,ha⟩ := oddU hu
        obtain ⟨c,hc⟩ := he
        omega
      simp [hn, he.neg_pow]
    · rw [ho.neg_pow]
      by_cases h : s.card ∈ U
      · rw [if_pos h]; ring
      · have hz : fourierCoeff f s = 0 := by
          by_contra hn
          exact h (Finset.mem_insert_of_mem (cover s ho
            (fun he => h (he ▸ Finset.mem_insert_self 1 A)) hn))
        simp [h,hz]
  have bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |∑ j ∈ U, layer f j*t^(b*j)| ≤ 1 := by
    have ht' : |t^b| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht.1 _)]
      simpa using pow_le_pow_left₀ ht.1 ht.2 b
    have hp := abs_le.mp (diagonal_bound f hf (t^b) ht')
    have hm := abs_le.mp (diagonal_bound f hf (-(t^b)) (by simpa using ht'))
    have e := oddpart (t^b)
    simp_rw [← pow_mul] at hp e
    exact abs_le.mpr ⟨by linarith only [hp.1,hm.2,e], by linarith only [hp.2,hm.1,e]⟩
  have h := (div_le_iff₀ (Dpos b 1 1)).mp
    ((isolate b A (layer f) h1).trans (energy_bound U b (layer f) bound))
  simpa [w, D, layer_one, two_mul] using h

private noncomputable def edge (j : ℕ) : ℝ := ((j : ℝ)-1)/(1+(j : ℝ)+1)

private theorem edge_step (k j : ℕ) (h : 6*(k+1)+1 ≤ j) :
    2*(k : ℝ)+2 ≤ (2*(k : ℝ)+3)*edge j := by
  have hr : 6*((k : ℝ)+1)+1 ≤ (j : ℝ) := by exact_mod_cast h
  unfold edge
  rw [← mul_div_assoc, le_div_iff₀ (show 0 < 1+(j : ℝ)+1 by positivity)]
  nlinarith only [hr]

private theorem product_floor (r : ℕ → ℕ) (m : ℕ)
    (h : ∀ k ≤ m, 6*(k+1)+1 ≤ r k) :
    4 ≤ 3*(2*(m : ℝ)+3)*(∏ k ∈ Finset.range (m+1), edge (r k))^2 := by
  induction m with
  | zero =>
    have h0 : (2 : ℝ) ≤ 3*edge (r 0) := by
      simpa using edge_step 0 (r 0) (h 0 le_rfl)
    have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h0
    simpa [Finset.prod_range_succ] using
      (show (4 : ℝ) ≤ 3*3*(edge (r 0))^2 by nlinarith only [hs])
  | succ m ih =>
    have hi := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have he := edge_step (m+1) (r (m+1)) (h _ le_rfl)
    push_cast at he
    have hs := mul_self_le_mul_self
      (show 0 ≤ 2*((m : ℝ)+1)+2 by positivity) he
    have step : 2*(m : ℝ)+3 ≤ (2*(m : ℝ)+5)*(edge (r (m+1)))^2 := by
      apply (mul_le_mul_iff_of_pos_left (show 0 < 2*(m : ℝ)+5 by positivity)).mp
      nlinarith only [hs]
    have hp := mul_le_mul_of_nonneg_right step
      (sq_nonneg (∏ k ∈ Finset.range (m+1), edge (r k)))
    rw [Finset.prod_range_succ]
    push_cast
    nlinarith only [hi,hp]

/-- With the nonlinear odd levels listed increasingly, it suffices that
the `k`th such level be at least `6*k+1` (one-based). No restriction is
placed on even levels, and consecutive occupied levels may be adjacent odds. -/
theorem sparse_odd_sharp {n m : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (r : ℕ → ℕ) (hr : StrictMono r)
    (hg : ∀ k ≤ m, 6*(k+1)+1 ≤ r k ∧ Odd (r k))
    (cover : ∀ s : Finset (Fin n), Odd s.card → s.card ≠ 1 → fourierCoeff f s ≠ 0 →
      ∃ k ≤ m, r k = s.card)
    (last_le : r m ≤ fourierDegree f) :
    |singletonSum f| ≤ Real.sqrt (fourierDegree f) := by
  classical
  let V := Finset.range (m+1)
  let A := V.image r
  have hA (j : ℕ) (hj : j ∈ A) : 3 ≤ j ∧ Odd j := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨hl,ho⟩ := hg k hkm
    exact ⟨by omega, ho⟩
  have hc (s : Finset (Fin n)) (ho : Odd s.card) (hne : s.card ≠ 1)
      (hs : fourierCoeff f s ≠ 0) : s.card ∈ A := by
    obtain ⟨k,hk,he⟩ := cover s ho hne hs
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),he⟩
  have H := odd_layer_product_bound f hf A hA hc 1
  have cap : (singletonSum f * ∏ j ∈ A, edge j)^2 ≤ 3 := by
    convert H using 1 <;> norm_num [edge]
  have reindex : (∏ j ∈ A, edge j) = ∏ k ∈ V, edge (r k) :=
    Finset.prod_image (fun _ _ _ _ e => hr.injective e)
  rw [reindex] at cap
  have floor' : 4 ≤ 3*(2*(m : ℝ)+3)*(∏ k ∈ V, edge (r k))^2 :=
    product_floor r m (fun k hk => (hg k hk).1)
  have lo := mul_le_mul_of_nonneg_left floor' (sq_nonneg (singletonSum f))
  have hi := mul_le_mul_of_nonneg_left cap (show 0 ≤ 3*(2*(m : ℝ)+3) by positivity)
  have hnat : 6*m+7 ≤ fourierDegree f := by have := (hg m le_rfl).1; omega
  have hd : 6*(m : ℝ)+7 ≤ (fourierDegree f : ℝ) := by exact_mod_cast hnat
  have hsq : (singletonSum f)^2 ≤ (fourierDegree f : ℝ) := by
    nlinarith only [lo, hi, hd, Nat.cast_nonneg m (R := ℝ)]
  by_contra! h
  have he := mul_self_lt_mul_self (Real.sqrt_nonneg _) h
  rw [← sq, sq_abs, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at he
  exact (not_lt_of_ge hsq) he

end SparseOddLayers
```
