```lean
namespace MellinSieve

open MeasureTheory

noncomputable def multiplier (j k : ℕ) : ℝ :=
  ((k : ℝ) - j) / ((k : ℝ) + j + 1)

noncomputable def sieve (m : ℕ) (D : Finset ℕ) (j : ℕ) : ℝ :=
  ∏ k ∈ D, multiplier (m*j) (m*k)

noncomputable def oddCoeff {n : ℕ} (f : Cube (Fin n) → ℝ)
    (s : Finset (Fin n)) : ℝ :=
  if Even s.card then 0 else fourierCoeff f s

private noncomputable def energy {α : Type*} [Fintype α]
    (p : α → ℕ) (a : α → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j / ((p i : ℝ) + p j + 1)

private theorem energy_integral {α : Type*} [Fintype α]
    (p : α → ℕ) (a : α → ℝ) :
    (∫ x : ℝ in (0 : ℝ)..1, (∑ i, a i * x^(p i))^2) = energy p a := by
  classical
  have linSum (u : Finset α) (h : α → ℝ → ℝ)
      (hh : ∀ i, Continuous (h i)) :
      Continuous (fun x => ∑ i ∈ u, h i x) ∧
        (∫ x : ℝ in (0 : ℝ)..1, ∑ i ∈ u, h i x) =
          ∑ i ∈ u, ∫ x : ℝ in (0 : ℝ)..1, h i x := by
    induction u using Finset.induction_on with
    | empty =>
      constructor
      · simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · simp
    | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hh i).add ih.1, ?_⟩
      rw [intervalIntegral.integral_add ((hh i).intervalIntegrable _ _)
        (ih.1.intervalIntegrable _ _), ih.2]
  have monoInt (k : ℕ) :
      (∫ x : ℝ in (0 : ℝ)..1, x^k) = 1 / ((k : ℝ) + 1) := by
    simp [integral_pow]
  have pt (x : ℝ) : (∑ i, a i * x^(p i))^2 =
      ∑ i, ∑ j, (a i * a j) * x^(p i + p j) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  let g (i j : α) (x : ℝ) := (a i * a j) * x^(p i + p j)
  have hc (i j : α) : Continuous (g i j) := by dsimp [g]; fun_prop
  have hj (i : α) := linSum (Finset.univ : Finset α) (g i) (hc i)
  have hi := linSum (Finset.univ : Finset α)
    (fun i x => ∑ j, g i j x) (fun i => (hj i).1)
  simp_rw [pt]
  change (∫ x : ℝ in (0 : ℝ)..1, ∑ i, ∑ j, g i j x) = energy p a
  rw [hi.2]
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [(hj i).2]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, monoInt, Nat.cast_add]
  ring

private theorem energy_nonneg {α : Type*} [Fintype α]
    (p : α → ℕ) (a : α → ℝ) : 0 ≤ energy p a := by
  rw [← energy_integral]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  exact sq_nonneg _

private theorem energy_step {α : Type*} [Fintype α]
    (p : α → ℕ) (a : α → ℝ) (k : ℕ) :
    energy p a - energy p (fun i => a i * multiplier (p i) k) =
      (2*(k : ℝ)+1) * (∑ i, a i / ((k : ℝ) + p i + 1))^2 := by
  classical
  have pt (i j : α) :
      a i * a j / ((p i : ℝ) + p j + 1) -
        (a i * multiplier (p i) k) * (a j * multiplier (p j) k) /
          ((p i : ℝ) + p j + 1) =
      (2*(k : ℝ)+1) * (a i / ((k : ℝ)+p i+1)) *
        (a j / ((k : ℝ)+p j+1)) := by
    have h₁ : (p i : ℝ) + p j + 1 ≠ 0 := by positivity
    have h₂ : (k : ℝ) + p i + 1 ≠ 0 := by positivity
    have h₃ : (k : ℝ) + p j + 1 ≠ 0 := by positivity
    unfold multiplier
    field_simp [h₁,h₂,h₃] <;> ring
  unfold energy
  simp only [← Finset.sum_sub_distrib, pt]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  ring

private theorem energy_filtered {α : Type*} [Fintype α]
    (j : α → ℕ) (a : α → ℝ) (m : ℕ) (D : Finset ℕ) :
    energy (fun i => m*j i) (fun i => a i * sieve m D (j i)) ≤
      energy (fun i => m*j i) a := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [sieve]
  | @insert k D hk ih =>
    let p (i : α) := m*j i
    let v (i : α) := a i * sieve m D (j i)
    have h := energy_step p v (m*k)
    have hpos : 0 ≤ (2*((m*k : ℕ) : ℝ)+1) *
        (∑ i, v i / (((m*k : ℕ) : ℝ) + p i + 1))^2 := by positivity
    have step : energy p (fun i => v i * multiplier (p i) (m*k)) ≤ energy p v := by
      linarith only [h,hpos]
    have eq (i : α) : a i * sieve m (insert k D) (j i) =
        v i * multiplier (p i) (m*k) := by
      simp only [sieve, Finset.prod_insert hk, v, p]
      ring
    simp_rw [eq]
    exact step.trans ih

private noncomputable def diag {n : ℕ} (f : Cube (Fin n) → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset (Fin n), fourierCoeff f s * z^s.card

private theorem diag_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (z : ℝ) (hz : |z| ≤ 1) : |diag f z| ≤ 1 := by
  classical
  let w (x : Cube (Fin n)) := ∏ i, (1 + z * sign (x i))
  have expw (x : Cube (Fin n)) :
      w x = ∑ s : Finset (Fin n), z^s.card * character s x := by
    dsimp only [w]
    rw [Finset.prod_one_add]
    simp [Finset.prod_mul_distrib,character]
  have ort (s : Finset (Fin n)) :
      average (character s) = if s = ∅ then 1 else 0 := by
    have hempty (x : Cube (Fin n)) : character (∅ : Finset (Fin n)) x = 1 := by
      simp [character]
    simpa only [hempty, mul_one] using cut_orth s (∅ : Finset (Fin n))
  have normw : average w = 1 := by
    change average (fun x => w x) = 1
    simp_rw [expw, cut_avg_sum, cut_avg_scale, ort]
    simp [mul_ite]
  have resp : average (fun x => f x * w x) = diag f z := by
    simp_rw [expw, Finset.mul_sum]
    rw [cut_avg_sum]
    apply Finset.sum_congr rfl
    intro s _
    have eq (x : Cube (Fin n)) : f x * (z^s.card * character s x) =
        z^s.card * (f x * character s x) := by ring
    simp_rw [eq]
    rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n))) f s]
    ring
  have hw (x : Cube (Fin n)) : 0 ≤ w x := by
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    cases h : x i <;> simp [sign] <;> linarith
  have hbox (x : Cube (Fin n)) : -w x ≤ f x * w x ∧ f x * w x ≤ w x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> linarith only [hw x]
  have avg_le (u v : Cube (Fin n) → ℝ) (h : ∀ x, u x ≤ v x) :
      average u ≤ average v :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
  have h₁ := avg_le (fun x => -w x) (fun x => f x * w x) (fun x => (hbox x).1)
  have h₂ := avg_le (fun x => f x * w x) w (fun x => (hbox x).2)
  have hn : average (fun x => -w x) = -average w := by
    simp [average, Finset.sum_neg_distrib]
  exact abs_le.mpr ⟨by linarith only [h₁,hn,normw,resp],
    by linarith only [h₂,normw,resp]⟩

private theorem odd_energy_le {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (m : ℕ) :
    energy (fun s : Finset (Fin n) => m*s.card) (oddCoeff f) ≤ 1 := by
  classical
  have term (u z : ℝ) (k : ℕ) :
      (if Even k then 0 else u) * z^k = (u*z^k-u*(-z)^k)/2 := by
    rcases Nat.even_or_odd k with h | h
    · rw [if_pos h, h.neg_pow]
      ring
    · have he : ¬ Even k := by
        obtain ⟨v,hv⟩ := h
        rintro ⟨w,hw⟩
        omega
      rw [if_neg he, h.neg_pow]
      ring
  have oddDiag (z : ℝ) :
      (∑ s : Finset (Fin n), oddCoeff f s * z^s.card) =
        (diag f z - diag f (-z))/2 := by
    simp only [oddCoeff, term, ← Finset.sum_div, Finset.sum_sub_distrib, diag]
  rw [← energy_integral]
  have bound (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (∑ s : Finset (Fin n), oddCoeff f s * x^(m*s.card))^2 ≤ 1 := by
    have hz : |x^m| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1 m)]
      exact pow_le_one₀ hx.1 hx.2
    have hnz : |-(x^m)| ≤ 1 := by simpa using hz
    obtain ⟨h₁,h₂⟩ := abs_le.mp (diag_bound f hf (x^m) hz)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (diag_bound f hf (-(x^m)) hnz)
    simp only [pow_mul, oddDiag]
    let t := (diag f (x^m) - diag f (-(x^m)))/2
    change t^2 ≤ 1
    have hl : 0 ≤ 1+t := by dsimp only [t]; linarith
    have hu : 0 ≤ 1-t := by dsimp only [t]; linarith
    nlinarith only [mul_nonneg hl hu]
  calc
    _ ≤ ∫ _x : ℝ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) _ _ bound
      all_goals apply Continuous.intervalIntegrable; fun_prop
    _ = 1 := by simp

theorem singleton_sieve {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (m : ℕ) (D : Finset ℕ)
    (htail : 0 ≤ ∑ s ∈ (Finset.univ.filter (fun s : Finset (Fin n) => s.card ≠ 1)),
      oddCoeff f s * sieve m D s.card / ((m : ℝ) + ((m*s.card : ℕ) : ℝ) + 1)) :
    singletonSum f * sieve m D 1 ≤ Real.sqrt (2*(m : ℝ)+1) := by
  classical
  let p (s : Finset (Fin n)) := m*s.card
  let g (s : Finset (Fin n)) := oddCoeff f s * sieve m D s.card
  let M : ℝ := 2*(m : ℝ)+1
  let v (s : Finset (Fin n)) := g s / ((m : ℝ) + p s + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : energy p g ≤ 1 :=
    (energy_filtered Finset.card (oddCoeff f) m D).trans (odd_energy_le f hf m)
  have hn := energy_nonneg p (fun s => g s * multiplier (p s) m)
  have hr := energy_step p g m
  have hsq : M * (∑ s, v s)^2 ≤ 1 := by
    change _ = M * (∑ s, v s)^2 at hr
    linarith only [hr,hn,hb]
  have hu : M * (∑ s, v s) ≤ Real.sqrt M := by
    by_contra! h
    have hh := mul_self_lt_mul_self (Real.sqrt_nonneg M) h
    nlinarith only [hh, Real.sq_sqrt hM.le, mul_le_mul_of_nonneg_left hsq hM.le]
  let U := Finset.univ.filter (fun s : Finset (Fin n) => s.card = 1)
  have eqU : U = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext s
    constructor
    · intro hs
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
    · intro hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_singleton _⟩
  have oneSum : ∑ s ∈ U, v s = singletonSum f * sieve m D 1 / M := by
    rw [eqU,Finset.sum_image]
    · simp only [v,g,p,oddCoeff,Finset.card_singleton,if_neg (by decide : ¬ Even (1 : ℕ)),
        mul_one, ← Finset.sum_div, ← Finset.sum_mul, singletonSum, M]
      ring
    · intro i _ j _ he
      simpa using he
  have comp : Uᶜ = Finset.univ.filter (fun s : Finset (Fin n) => s.card ≠ 1) := by
    ext s
    simp [U]
  have split := Finset.sum_add_sum_compl U v
  rw [oneSum,comp] at split
  have lo : singletonSum f * sieve m D 1 / M ≤ ∑ s, v s := by
    change 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card ≠ 1), v s at htail
    linarith only [split,htail]
  change singletonSum f * sieve m D 1 ≤ Real.sqrt M
  exact ((div_le_iff₀ hM).mp lo).trans (by simpa only [mul_comm M] using hu)

noncomputable def tailLevel {n : ℕ} (f : Cube (Fin n) → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ.filter (fun s : Finset (Fin n) => s.card ≠ 1)),
    if s.card = k then oddCoeff f s else 0

/-- Scan the signed level sums in increasing order. Killing a level reverses
the orientation of every later level and preserves every earlier sign. -/
noncomputable def turnSet (m : ℕ) (a : ℕ → ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 =>
    let D := turnSet m a k
    if 1 < k ∧ a k * sieve m D k < 0 then insert k D else D

private theorem multiplier_nonneg {u v : ℕ} (h : u ≤ v) : 0 ≤ multiplier u v := by
  unfold multiplier
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

private theorem turn_spec (m : ℕ) (a : ℕ → ℝ) (N : ℕ) :
    (∀ k ∈ turnSet m a N, 1 < k ∧ k < N) ∧
    ∀ j, 1 < j → j < N → 0 ≤ a j * sieve m (turnSet m a N) j := by
  induction N with
  | zero => simp [turnSet]
  | succ k ih =>
    let D := turnSet m a k
    change (∀ l ∈ D, 1 < l ∧ l < k) ∧
      (∀ j, 1 < j → j < k → 0 ≤ a j * sieve m D j) at ih
    obtain ⟨hD,hpos⟩ := ih
    have hk : k ∉ D := fun h => (Nat.lt_irrefl k) (hD k h).2
    have step : turnSet m a (k+1) =
        if 1 < k ∧ a k * sieve m D k < 0 then insert k D else D := by rfl
    rw [step]
    by_cases h : 1 < k ∧ a k * sieve m D k < 0
    · rw [if_pos h]
      constructor
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ⟨h.1,Nat.lt_succ_self _⟩
        · exact ⟨(hD l hl).1,Nat.lt_succ_of_lt (hD l hl).2⟩
      · intro j h1 hj
        have eq : sieve m (insert k D) j = multiplier (m*j) (m*k) * sieve m D j := by
          simp [sieve,hk]
        rw [eq,mul_left_comm (a j)]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · exact mul_nonneg (multiplier_nonneg (Nat.mul_le_mul_left m hj'.le))
            (hpos j h1 hj')
        · simp [multiplier]
    · rw [if_neg h]
      refine ⟨fun l hl => ⟨(hD l hl).1,Nat.lt_succ_of_lt (hD l hl).2⟩, ?_⟩
      intro j h1 hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hpos j h1 hj'
      · exact le_of_not_gt (fun hn => h ⟨h1,hn⟩)

theorem signed_turn_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (m : ℕ) :
    singletonSum f * sieve m (turnSet m (tailLevel f) (fourierDegree f + 1)) 1 ≤
      Real.sqrt (2*(m : ℝ)+1) := by
  classical
  let A := tailLevel f
  let d := fourierDegree f
  let D := turnSet m A (d+1)
  let w (k : ℕ) : ℝ := sieve m D k / ((m : ℝ) + ((m*k : ℕ) : ℝ) + 1)
  have small (k : ℕ) (hk : k ≤ 1) : A k = 0 := by
    change tailLevel f k = 0
    unfold tailLevel
    apply Finset.sum_eq_zero
    intro s hs
    have hn : s.card ≠ 1 := (Finset.mem_filter.mp hs).2
    by_cases he : s.card = k
    · have h0 : s.card = 0 := by omega
      simp [he,oddCoeff,show k = 0 by omega]
    · simp [he]
  have hsum : 0 ≤ ∑ k ∈ Finset.range (d+1), A k * w k := by
    apply Finset.sum_nonneg
    intro k hk
    by_cases h1 : 1 < k
    · dsimp only [w]
      rw [← mul_div_assoc]
      exact div_nonneg ((turn_spec m A (d+1)).2 k h1 (Finset.mem_range.mp hk)) (by positivity)
    · simp [small k (by omega)]
  apply singleton_sieve f hf m D
  calc
    0 ≤ ∑ k ∈ Finset.range (d+1), A k * w k := hsum
    _ = _ := by
      simp only [A,tailLevel,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single s.card]
      · simp [w,mul_div_assoc]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hnot
        have hz : fourierCoeff f s = 0 := by
          by_contra hn
          have hd : s.card ≤ d :=
            Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
          exact hnot (Finset.mem_range.mpr (by omega))
        simp [oddCoeff,hz]

/-- An unconditional bound depending on the harmonic cost of sign changes,
rather than on the number of supported Fourier levels. -/
theorem oscillation_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (m : ℕ) (hm : 0 < m) :
    let D := turnSet m (tailLevel f) (fourierDegree f + 1)
    singletonSum f ≤ Real.sqrt (2*(m : ℝ)+1) *
      Real.exp ((2+(m : ℝ)⁻¹) * ∑ k ∈ D, ((k : ℝ)-1)⁻¹) := by
  classical
  let D := turnSet m (tailLevel f) (fourierDegree f + 1)
  let B (k : ℕ) : ℝ := (2+(m : ℝ)⁻¹) * ((k : ℝ)-1)⁻¹
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have fac (k : ℕ) (hk : k ∈ D) :
      1 ≤ multiplier (m*1) (m*k) * Real.exp (B k) := by
    have hkN := ((turn_spec m (tailLevel f) (fourierDegree f + 1)).1 k hk).1
    have hkR : (1 : ℝ) < k := by exact_mod_cast hkN
    have hp : 0 ≤ multiplier (m*1) (m*k) :=
      multiplier_nonneg (Nat.mul_le_mul_left m hkN.le)
    have hden : 0 < (m : ℝ) * k + m + 1 := by positivity
    have eq : multiplier (m*1) (m*k) * (1 + B k) = 1 := by
      simp only [multiplier,B,Nat.cast_mul,Nat.cast_one,mul_one]
      field_simp [hmR.ne', (sub_pos.mpr hkR).ne', hden.ne'] <;> ring
    rw [← eq]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (B k)]) hp
  have boundProd (s : Finset ℕ) (hsub : s ⊆ D) :
      1 ≤ sieve m s 1 * Real.exp (∑ k ∈ s, B k) := by
    induction s using Finset.induction_on with
    | empty => simp [sieve]
    | @insert k s hk ih =>
      have h1 := fac k (hsub (Finset.mem_insert_self _ _))
      have h2 := ih (fun i hi => hsub (Finset.mem_insert_of_mem hi))
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (multiplier (m*1) (m*k) * Real.exp (B k)) *
              (sieve m s 1 * Real.exp (∑ i ∈ s, B i)) :=
          mul_le_mul h1 h2 (by norm_num) (zero_le_one.trans h1)
        _ = _ := by
          simp only [sieve,Finset.prod_insert hk,Finset.sum_insert hk,Real.exp_add]
          ring
  let E := Real.exp (∑ k ∈ D, B k)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have prod : 1 ≤ sieve m D 1 * E := boundProd D (fun _ hi => hi)
  have heq : (∑ k ∈ D, B k) = (2+(m : ℝ)⁻¹) * ∑ k ∈ D, ((k : ℝ)-1)⁻¹ := by
    simp only [B,Finset.mul_sum]
  change singletonSum f ≤ Real.sqrt (2*(m : ℝ)+1) *
    Real.exp ((2+(m : ℝ)⁻¹) * ∑ k ∈ D, ((k : ℝ)-1)⁻¹)
  rw [← heq]
  change singletonSum f ≤ Real.sqrt (2*(m : ℝ)+1) * E
  by_cases hL : 0 ≤ singletonSum f
  · calc
      singletonSum f = singletonSum f * 1 := (mul_one _).symm
      _ ≤ singletonSum f * (sieve m D 1 * E) := mul_le_mul_of_nonneg_left prod hL
      _ = (singletonSum f * sieve m D 1) * E := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (signed_turn_bound f hf m) hE
  · exact (le_of_not_ge hL).trans (mul_nonneg (Real.sqrt_nonneg _) hE)

end MellinSieve
```
