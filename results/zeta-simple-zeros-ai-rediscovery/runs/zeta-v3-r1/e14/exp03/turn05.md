```lean
namespace RepeatedDivision

open Filter MeasureTheory Set
open scoped Topology

private theorem absorb_linear {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hab : a ≤ c * Real.exp (2*b)) (u : ℝ) :
    a*(u-b) ≤ (c/2)*Real.exp (2*u) := by
  by_cases hu : 0 ≤ u-b
  · have he : 2*(u-b) ≤ Real.exp (2*(u-b)) := by
      linarith only [Real.add_one_le_exp (2*(u-b))]
    calc
      _ ≤ (c*Real.exp (2*b))*(u-b) := mul_le_mul_of_nonneg_right hab hu
      _ = (c/2*Real.exp (2*b))*(2*(u-b)) := by ring
      _ ≤ (c/2*Real.exp (2*b))*Real.exp (2*(u-b)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring
  · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hu)).trans (by positivity)

private theorem power_envelope {c L u : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hu : 0 ≤ u)
    (n : ℕ) (hn : (n : ℝ) ≤ c*Real.exp (2*L)) :
    u^n ≤ L^n * Real.exp ((c/2)*Real.exp (2*u)) := by
  have hL₀ : 0 < L := by linarith
  have hdiv : (n : ℝ)/L ≤ n :=
    (div_le_iff₀ hL₀).mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)
  have he := absorb_linear hc (show 0 ≤ (n:ℝ)/L by positivity) (hdiv.trans hn) u
  have he' : (n:ℝ)*(u/L-1) ≤ (c/2)*Real.exp (2*u) := by
    calc
      _ = ((n:ℝ)/L)*(u-L) := by field_simp [hL₀.ne']
      _ ≤ _ := he
  have ht : u/L ≤ Real.exp (u/L-1) := by linarith only [Real.add_one_le_exp (u/L-1)]
  calc
    u^n = (L*(u/L))^n := by rw [mul_comm L (u/L), div_mul_cancel₀ _ hL₀.ne']
    _ ≤ (L*Real.exp (u/L-1))^n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hL₀.le) _
    _ = L^n * Real.exp ((n:ℝ)*(u/L-1)) := by rw [mul_pow, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by positivity)

theorem scalar_envelope {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 0 ≤ u →
      u^n * Real.exp (2*u - c*Real.exp (2*u)) ≤
        (C*Real.log ((n:ℝ)+2))^n * Real.exp (-u) := by
  let b := 1+3/c
  have hb : 1 ≤ b := by dsimp [b]; linarith [show 0 ≤ 3/c by positivity]
  have hb₀ : 0 < b := by linarith
  have hbc : 3 ≤ c * Real.exp (2*b) := by
    rw [mul_comm c]
    apply (div_le_iff₀ hc).mp
    have h := Real.add_one_le_exp (2*b)
    dsimp [b] at h
    linarith [show 0 ≤ 3/c by positivity]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (3*b)*(1+b/Real.log 2), by positivity, ?_⟩
  intro n hn u hu
  let l := Real.log ((n:ℝ)+2)
  let L := b+l
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have harg : 0 < (n:ℝ)+2 := by positivity
  have hl₂ : Real.log 2 ≤ l := Real.log_le_log (by norm_num) (by linarith)
  have hl : 0 ≤ l := hlog₂.le.trans hl₂
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL₀ : 0 ≤ L := by linarith
  have hlpow : (n:ℝ)+2 ≤ Real.exp (2*l) := by
    calc
      _ = Real.exp l := (Real.exp_log harg).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hnL : (n:ℝ) ≤ c*Real.exp (2*L) := by
    calc
      _ ≤ 1*((n:ℝ)+2) := by linarith
      _ ≤ (c*Real.exp (2*b))*Real.exp (2*l) :=
        mul_le_mul (by linarith) hlpow harg.le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; dsimp [L]; ring_nf
  have hlin := absorb_linear hc (by norm_num : (0:ℝ) ≤ 3) hbc u
  have hsurplus : (c/2)*Real.exp (2*u) + (2*u-c*Real.exp (2*u)) ≤ 3*b-u := by
    linarith only [hlin]
  have hbudget : b ≤ (b/Real.log 2)*l := by
    calc
      b = (b/Real.log 2)*Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl₂ (by positivity)
  have hscale : L*Real.exp (3*b) ≤ (Real.exp (3*b)*(1+b/Real.log 2))*l := by
    have h : L ≤ (1+b/Real.log 2)*l := by dsimp [L]; linarith only [hbudget]
    calc
      _ ≤ ((1+b/Real.log 2)*l)*Real.exp (3*b) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by ring
  have hraise : Real.exp (3*b) ≤ Real.exp (3*b)^n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) hn₁)
  calc
    _ ≤ (L^n * Real.exp ((c/2)*Real.exp (2*u))) *
        Real.exp (2*u-c*Real.exp (2*u)) :=
      mul_le_mul_of_nonneg_right (power_envelope hc hL hu n hnL) (Real.exp_pos _).le
    _ = L^n * Real.exp ((c/2)*Real.exp (2*u) + (2*u-c*Real.exp (2*u))) := by
      rw [mul_assoc, Real.exp_add]
    _ ≤ L^n * Real.exp (3*b-u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsurplus) (pow_nonneg hL₀ _)
    _ = (L^n*Real.exp (3*b))*Real.exp (-u) := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    _ ≤ (L*Real.exp (3*b))^n * Real.exp (-u) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hraise (pow_nonneg hL₀ _))
        (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale n)
      (Real.exp_pos _).le

private theorem exponential_mass :
    (∫ u in Ioi (0:ℝ), Real.exp (-u)) = 1 := by
  let F := fun u : ℝ => -Real.exp (-u)
  have h (u : ℝ) : HasDerivAt F (Real.exp (-u)) u := by
    have hd : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    first
    | simpa [F] using (hd.exp.const_mul (-1 : ℝ))
    | convert hd.exp.neg using 1 <;> first | rfl | (funext x; rfl) | simp
  have ht : Tendsto F atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [F, Function.comp_def] using H.neg
  have H : (∫ u in Ioi (0:ℝ), Real.exp (-u)) = 0-F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg (h 0).continuousAt.continuousWithinAt
      (fun x _ => h x) (fun x _ => (Real.exp_pos _).le) ht
  simpa [F] using H

theorem scalar_moment {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun u : ℝ => u^n * Real.exp (2*u-c*Real.exp (2*u))) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), u^n * Real.exp (2*u-c*Real.exp (2*u))) ≤
        (C*Real.log ((n:ℝ)+2))^n := by
  obtain ⟨C, hC, henv⟩ := scalar_envelope hc
  refine ⟨C, hC, ?_⟩
  intro n hn
  let K := (C*Real.log ((n:ℝ)+2))^n
  have hu : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), u ∈ Ioi (0:ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    by_contra h
    have he := exponential_mass
    rw [integral_undef h] at he
    norm_num at he
  have hmajor : IntegrableOn (fun u : ℝ => K*Real.exp (-u)) (Ioi 0) :=
    hbase.const_mul _
  have hdom : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      u^n*Real.exp (2*u-c*Real.exp (2*u)) ≤ K*Real.exp (-u) :=
    hu.mono fun u h => henv n hn u (le_of_lt h)
  have hc' : Continuous (fun u : ℝ => u^n*Real.exp (2*u-c*Real.exp (2*u))) := by fun_prop
  have hlow : IntegrableOn (fun u : ℝ => u^n*Real.exp (2*u-c*Real.exp (2*u))) (Ioi 0) := by
    apply hmajor.mono' hc'.aestronglyMeasurable
    filter_upwards [hu, hdom] with u hup hd
    have hp : 0 ≤ u := le_of_lt hup
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hp _) (Real.exp_pos _).le)]
      using hd
  refine ⟨hlow, ?_⟩
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), K*Real.exp (-u) := integral_mono_ae hlow hmajor hdom
    _ = _ := by rw [integral_const_mul, exponential_mass, mul_one]

theorem invert_count_bound {n A : ℝ} (hn : 0 ≤ n) (hA : 1 ≤ A)
    (h : n ≤ A * Real.log (n+2)) :
    n ≤ 2*A*Real.log (2*A) := by
  have ha : 0 < A := by linarith
  have hx : 0 < n+2 := by linarith
  have hy : 0 < 2*A := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht ha.le
  have he : A*((n+2)/(2*A)) = (n+2)/2 := by field_simp [ha.ne'] <;> ring
  nlinarith only [h, hm, he, hA]

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end RepeatedDivision
```
