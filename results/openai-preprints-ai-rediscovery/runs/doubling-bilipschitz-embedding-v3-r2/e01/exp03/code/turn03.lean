import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


theorem ann_dyadic (r : ℝ) (hr : 0 < r) :
    ∃ j : ℤ, (2:ℝ)^j ≤ r ∧ r < 2 * (2:ℝ)^j := by
  let j : ℤ := ⌊Real.log r / Real.log 2⌋
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (n : ℤ) : Real.exp ((n : ℝ) * Real.log 2) = (2:ℝ)^n := by
    rw [Real.exp_int_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have ha : (j : ℝ) * Real.log 2 ≤ Real.log r :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hb : Real.log r < ((j : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨j, ?_, ?_⟩
  · calc
      (2:ℝ)^j = _ := (he j).symm
      _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr ha
      _ = r := Real.exp_log hr
  · calc
      r = Real.exp (Real.log r) := (Real.exp_log hr).symm
      _ < Real.exp (((j : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hb
      _ = (2:ℝ)^(j+1) := by simpa using he (j+1)
      _ = 2 * (2:ℝ)^j := by rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; simp [mul_comm]

abbrev AnnShell {X : Type*} [MetricSpace X] (o : X) (t : ℝ) :=
  {x : X // t/2 ≤ dist x o ∧ dist x o ≤ 8*t}

theorem ann_extend {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    (o : X) (t D : ℝ) (ht : 0 < t) (hD : 0 ≤ D)
    (f : AnnShell o t → E)
    (hf : ∀ x y : AnnShell o t, dist (x:X) (y:X) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * dist (x:X) (y:X)) :
    ∃ g : X → E, (∀ x, ‖g x‖ ≤ 16*t*D) ∧
      ∀ x y, (1/2 < dist x o/t ∧ dist x o/t < 8) →
        (1/2 < dist y o/t ∧ dist y o/t < 8) →
        dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D * dist x y := by
  classical
  let OK (x : X) := t/2 ≤ dist x o ∧ dist x o ≤ 8*t
  have inside (x : X) (h : 1/2 < dist x o/t ∧ dist x o/t < 8) : OK x := by
    constructor
    · linarith [(lt_div_iff₀ ht).mp h.1]
    · exact ((div_lt_iff₀ ht).mp h.2).le
  by_cases hn : ∃ z, OK z
  · obtain ⟨z, hz⟩ := hn
    let c : AnnShell o t := ⟨z, hz⟩
    let g (x : X) : E := if hx : OK x then f ⟨x,hx⟩ - f c else 0
    refine ⟨g, ?_, ?_⟩
    · intro x
      by_cases hx : OK x
      · have hd : dist x z ≤ 16*t := by
          have h := dist_triangle x o z
          rw [dist_comm o z] at h
          linarith [hx.2, hz.2]
        calc
          ‖g x‖ = dist (f ⟨x,hx⟩) (f c) := by simp [g, hx, dist_eq_norm]
          _ ≤ D * dist x z := (hf _ c).2
          _ ≤ D * (16*t) := mul_le_mul_of_nonneg_left hd hD
          _ = _ := by ring
      · simp only [g, dif_neg hx, norm_zero]
        positivity
    · intro x y hx hy
      simpa only [g, dif_pos (inside x hx), dif_pos (inside y hy), dist_sub_right] using
        hf ⟨x, inside x hx⟩ ⟨y, inside y hy⟩
  · refine ⟨fun _ => 0, fun x => ?_, fun x y hx _ => (hn ⟨x, inside x hx⟩).elim⟩
    simp only [norm_zero]
    positivity

theorem ann_assemble {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    (o : X) (K : ℝ) (hK : 1 ≤ K) (b : Fin 4 → X → E)
    (hu : ∀ i x y, dist (b i x) (b i y) ≤ K * dist x y)
    (hl : ∀ x y, 0 < dist x o → dist x o ≤ dist y o → dist y o ≤ 2*dist x o →
      ∃ i, dist x y ≤ dist (b i x) (b i y)) :
    ∃ F : X → ℝ × (Fin 4 → E), ∀ x y,
      (1/3:ℝ)*dist x y ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ K*dist x y := by
  let F (x : X) : ℝ × (Fin 4 → E) := (dist x o, fun i => b i x)
  have lo (x y : X) (hxy : dist x o ≤ dist y o) :
      (1/3:ℝ)*dist x y ≤ dist (F x) (F y) := by
    by_cases h : 0 < dist x o ∧ dist y o ≤ 2*dist x o
    · obtain ⟨i, hi⟩ := hl x y h.1 hxy h.2
      have hb := dist_le_pi_dist (fun j => b j x) (fun j => b j y) i
      have hsmall : (1/3:ℝ)*dist x y ≤ dist x y := by linarith [dist_nonneg (x := x) (y := y)]
      exact (hsmall.trans (hi.trans hb)).trans (le_max_right _ _)
    · have hfar : 2*dist x o ≤ dist y o := by
        by_cases hx : 0 < dist x o
        · exact le_of_lt (lt_of_not_ge (fun hh => h ⟨hx,hh⟩))
        · linarith [le_of_not_gt hx]
      have htr := dist_triangle x o y
      rw [dist_comm o y] at htr
      have hrad : (1/3:ℝ)*dist x y ≤ dist (dist x o) (dist y o) := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith
      exact hrad.trans (le_max_left _ _)
  refine ⟨F, fun x y => ⟨?_, ?_⟩⟩
  · rcases le_total (dist x o) (dist y o) with h | h
    · exact lo x y h
    · simpa only [dist_comm y x, dist_comm (F y) (F x)] using lo y x h
  · have hd : dist x y ≤ K*dist x y := by
      simpa using mul_le_mul_of_nonneg_right hK (dist_nonneg : 0 ≤ dist x y)
    have hrad : dist (dist x o) (dist y o) ≤ dist x y := by
      rw [Real.dist_eq, abs_le]
      have h₁ := dist_triangle x y o
      have h₂ := dist_triangle y x o
      rw [dist_comm y x] at h₂
      constructor <;> linarith
    exact max_le (hrad.trans hd) ((dist_pi_le_iff (dist_nonneg.trans hd)).mpr (fun i => hu i x y))

theorem ann_op {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (x y : V) :
    dist (e x) (e y) ≤ max 1 ‖e.toContinuousLinearMap‖ * dist x y := by
  calc
    dist (e x) (e y) = ‖e (x-y)‖ := by rw [dist_eq_norm, map_sub]
    _ ≤ ‖e.toContinuousLinearMap‖ * ‖x-y‖ := e.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem ann_to_euclid {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) (hk : Module.finrank ℝ V = k) (K : ℝ)
    (F : X → V) (hf : ∀ x y, (1/3:ℝ)*dist x y ≤ dist (F x) (F y) ∧
      dist (F x) (F y) ≤ K*dist x y) :
    ∃ f : X → EuclideanSpace ℝ (Fin k),
      ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧ ∀ x y,
        a*dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D*a*dist x y := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearEquiv.ofFinrankEq V _ (by simpa using hk)).toContinuousLinearEquiv
  let M := max 1 ‖e.symm.toContinuousLinearMap‖
  let N := max 1 ‖e.toContinuousLinearMap‖
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : 0 < (1/3:ℝ)/M := by positivity
  refine ⟨fun x => e (F x), (1/3)/M, ha, max 1 (3*M*N*K), le_max_left _ _, ?_⟩
  intro x y
  constructor
  · have hback : dist (F x) (F y) ≤ M * dist (e (F x)) (e (F y)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using ann_op e.symm (e (F x)) (e (F y))
    calc
      1/3/M*dist x y = (1/3*dist x y)/M := by ring
      _ ≤ _ := (div_le_iff₀ hM).mpr (by simpa only [mul_comm M] using ((hf x y).1.trans hback))
  · calc
      dist (e (F x)) (e (F y)) ≤ N * dist (F x) (F y) := ann_op e _ _
      _ ≤ N * (K*dist x y) := mul_le_mul_of_nonneg_left (hf x y).2 hN.le
      _ = (3*M*N*K) * (1/3/M) * dist x y := by field_simp [hM.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) dist_nonneg

example (k : ℕ) :
    Module.finrank ℝ (ℝ × (Fin 4 → EuclideanSpace ℝ (Fin k))) = 4*k+1 := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_comm]



end Problem
