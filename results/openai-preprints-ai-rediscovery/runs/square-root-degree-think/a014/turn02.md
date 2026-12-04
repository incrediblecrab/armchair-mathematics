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
  have linSum {β : Type*} (u : Finset β) (h : β → ℝ → ℝ)
      (hh : ∀ i, Continuous (h i)) :
      Continuous (fun x => ∑ i ∈ u, h i x) ∧
        (∫ x : ℝ in (0 : ℝ)..1, ∑ i ∈ u, h i x) =
          ∑ i ∈ u, ∫ x : ℝ in (0 : ℝ)..1, h i x := by
    induction u using Finset.induction_on with
    | empty => simp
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
  have hj (i : α) := linSum Finset.univ (g i) (hc i)
  have hi := linSum Finset.univ (fun i x => ∑ j, g i j x) (fun i => (hj i).1)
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

end MellinSieve
```
