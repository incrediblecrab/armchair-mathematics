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


noncomputable def annWeight (s : ℝ) : ℝ :=
  max 0 (min 1 (min (2*s - 1) ((8-s)/4)))

theorem annWeight_bounds (s : ℝ) : 0 ≤ annWeight s ∧ annWeight s ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem annWeight_core {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 4) :
    annWeight s = 1 := by
  have h : 1 ≤ min (2*s - 1) ((8-s)/4) := le_min (by linarith) (by linarith)
  simp [annWeight, min_eq_left h]

theorem annWeight_support {s : ℝ} (hs : annWeight s ≠ 0) :
    1/2 < s ∧ s < 8 := by
  have h : 0 < min 1 (min (2*s - 1) ((8-s)/4)) := by
    by_contra! hn
    exact hs (max_eq_left hn)
  have h' := lt_of_lt_of_le h (min_le_right _ _)
  constructor
  · have := lt_of_lt_of_le h' (min_le_left _ _)
    linarith
  · have := lt_of_lt_of_le h' (min_le_right _ _)
    linarith

set_option maxHeartbeats 2000000 in
theorem annWeight_lip (s t : ℝ) :
    |annWeight s - annWeight t| ≤ 2 * |s-t| := by
  have h₁ := le_abs_self (s-t)
  have h₂ := neg_abs_le (s-t)
  have h₃ := abs_nonneg (s-t)
  rw [abs_le]
  simp only [annWeight, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem ann_smul_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) (u v M L : ℝ) (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hL : 0 ≤ L)
    (hpair : u ≠ 0 → v ≠ 0 → ‖p-q‖ ≤ L) :
    ‖u • p - v • q‖ ≤ |u-v| * M + L := by
  by_cases hu : u = 0
  · have h := mul_le_mul_of_nonneg_left hq (abs_nonneg v)
    simpa [hu, norm_smul, Real.norm_eq_abs] using
      (show |v| * ‖q‖ ≤ |v| * M + L by linarith)
  have hrest : |v| * ‖p-q‖ ≤ L := by
    by_cases hz : v = 0
    · simpa [hz] using hL
    · rw [abs_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_right hv' (norm_nonneg _)).trans
        (by simpa using hpair hu hz)
  calc
    ‖u • p - v • q‖ = ‖(u-v) • p + v • (p-q)‖ := by
      rw [sub_smul, smul_sub]
      congr 1
      abel
    _ ≤ ‖(u-v) • p‖ + ‖v • (p-q)‖ := norm_add_le _ _
    _ ≤ |u-v| * M + L := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg (u-v))) hrest

theorem ann_cutoff_lipschitz {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : X → ℝ) (hρ : ∀ x y, |ρ x - ρ y| ≤ dist x y)
    (t D : ℝ) (ht : 0 < t) (hD : 0 ≤ D)
    (g : X → E) (hb : ∀ x, ‖g x‖ ≤ 16*t*D)
    (hg : ∀ x y, (1/2 < ρ x/t ∧ ρ x/t < 8) →
      (1/2 < ρ y/t ∧ ρ y/t < 8) → ‖g x-g y‖ ≤ D * dist x y)
    (x y : X) :
    dist (annWeight (ρ x/t) • g x) (annWeight (ρ y/t) • g y) ≤
      33*D * dist x y := by
  have hd : |ρ x/t - ρ y/t| ≤ dist x y/t := by
    rw [← sub_div, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (hρ x y) ht.le
  have hw := (annWeight_lip (ρ x/t) (ρ y/t)).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
  have hm : 0 ≤ 16*t*D := by positivity
  rw [dist_eq_norm]
  calc
    _ ≤ |annWeight (ρ x/t) - annWeight (ρ y/t)| * (16*t*D) + D*dist x y :=
      ann_smul_estimate _ _ _ _ _ _ (hb x) (hb y)
        (annWeight_bounds _).1 (annWeight_bounds _).2
        (mul_nonneg hD dist_nonneg)
        (fun hx hy => hg x y (annWeight_support hx) (annWeight_support hy))
    _ ≤ (2 * (dist x y/t)) * (16*t*D) + D*dist x y :=
      add_le_add_left (mul_le_mul_of_nonneg_right hw hm) _
    _ = _ := by field_simp [ht.ne'] <;> ring

noncomputable def annPack {I X E : Type*} [Zero E]
    (A : I → X → Prop) (F : I → X → E) (x : X) : E := by
  classical
  exact if h : ∃ i, A i x then F h.choose x else 0

theorem annPack_eq {I X E : Type*} [Zero E]
    {A : I → X → Prop} (hu : ∀ x i j, A i x → A j x → i = j)
    (F : I → X → E) {x : X} {i : I} (hi : A i x) :
    annPack A F x = F i x := by
  classical
  have h : ∃ j, A j x := ⟨i, hi⟩
  simp only [annPack, dif_pos h]
  rw [hu x _ i h.choose_spec hi]

theorem annPack_lip {I X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    (A : I → X → Prop) (hu : ∀ x i j, A i x → A j x → i = j)
    (F : I → X → E) (hz : ∀ i x, ¬ A i x → F i x = 0)
    (L : ℝ) (hL : 0 ≤ L)
    (hl : ∀ i x y, dist (F i x) (F i y) ≤ L * dist x y)
    (x y : X) : dist (annPack A F x) (annPack A F y) ≤ 2*L*dist x y := by
  classical
  have lone (p q : X) (h : ¬ ∃ i, A i p ∧ A i q) :
      ‖annPack A F p‖ ≤ L * dist p q := by
    by_cases hp : ∃ i, A i p
    · obtain ⟨i, hi⟩ := hp
      rw [annPack_eq hu F hi]
      have hq : ¬ A i q := fun hq => h ⟨i, hi, hq⟩
      simpa [hz i q hq] using hl i p q
    · simpa [annPack, hp] using mul_nonneg hL (dist_nonneg : 0 ≤ dist p q)
  by_cases h : ∃ i, A i x ∧ A i y
  · obtain ⟨i, hx, hy⟩ := h
    rw [annPack_eq hu F hx, annPack_eq hu F hy]
    nlinarith only [hl i x y, mul_nonneg hL (dist_nonneg : 0 ≤ dist x y)]
  · have h' : ¬ ∃ i, A i y ∧ A i x := fun ⟨i, p, q⟩ => h ⟨i, q, p⟩
    have hx := lone x y h
    have hy := lone y x h'
    rw [dist_comm y x] at hy
    have ht := dist_triangle (annPack A F x) 0 (annPack A F y)
    simp only [dist_zero_right, dist_zero_left] at ht
    linarith

theorem ann_unique {r : ℝ} {i j : ℤ} (hc : i % 4 = j % 4)
    (hi : annWeight (r / (2:ℝ)^i) ≠ 0)
    (hj : annWeight (r / (2:ℝ)^j) ≠ 0) : i = j := by
  have noGap (a b : ℤ) (hab : a+4 ≤ b)
      (ha : annWeight (r / (2:ℝ)^a) ≠ 0)
      (hb : annWeight (r / (2:ℝ)^b) ≠ 0) : False := by
    have h₁ := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp (annWeight_support ha).2
    have h₂ := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp (annWeight_support hb).1
    have hm : (2:ℝ)^(a+4) ≤ 2^b := by
      exact zpow_le_zpow_right₀ (by norm_num) hab
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at hm
    norm_num at hm
    linarith
  by_contra h
  rcases (show i + 4 ≤ j ∨ j + 4 ≤ i by omega) with hh | hh
  · exact noGap i j hh hi hj
  · exact noGap j i hh hj hi

theorem ann_dyadic (r : ℝ) (hr : 0 < r) :
    ∃ j : ℤ, (2:ℝ)^j ≤ r ∧ r < 2 * (2:ℝ)^j := by
  let j : ℤ := ⌊Real.log r / Real.log 2⌋
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (n : ℤ) : Real.exp ((n : ℝ) * Real.log 2) = (2:ℝ)^n := by
    have hh : Real.log ((2:ℝ)^n) = (n:ℝ) * Real.log 2 := by
      first | rw [Real.log_zpow] | exact?
    rw [← hh, Real.exp_log (by positivity : 0 < (2:ℝ)^n)]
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

theorem ann_rad {X : Type*} [MetricSpace X] (o x y : X) :
    |dist x o - dist y o| ≤ dist x y := by
  rw [abs_le]
  have h₁ := dist_triangle x y o
  have h₂ := dist_triangle y x o
  rw [dist_comm y x] at h₂
  constructor <;> linarith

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
      simpa only [Real.dist_eq] using ann_rad o x y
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

theorem annular_gluing {S : Set RealL2} (o : S) (k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (charts : ∀ j : ℤ, ∃ f : AnnShell o ((2:ℝ)^j) → EuclideanSpace ℝ (Fin k),
      ∀ x y : AnnShell o ((2:ℝ)^j), dist (x:S) (y:S) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * dist (x:S) (y:S)) :
    AdmitsBiLipschitzEmbedding S (4*k+1) := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let t (j : ℤ) := (2:ℝ)^j
  have ht (j : ℤ) : 0 < t j := by dsimp [t]; positivity
  have hD₀ : 0 ≤ D := by linarith
  have he (j : ℤ) : ∃ g : S → E, (∀ x, ‖g x‖ ≤ 16*t j*D) ∧
      ∀ x y, (1/2 < dist x o/t j ∧ dist x o/t j < 8) →
        (1/2 < dist y o/t j ∧ dist y o/t j < 8) →
        dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ D*dist x y := by
    obtain ⟨f,hf⟩ := charts j
    exact ann_extend o (t j) D (ht j) hD₀ f hf
  choose g gb gp using he
  let w (j : ℤ) (x : S) := annWeight (dist x o / t j)
  let F (j : ℤ) (x : S) : E := w j x • g j x
  have lip (j : ℤ) (x y : S) : dist (F j x) (F j y) ≤ 33*D*dist x y := by
    apply ann_cutoff_lipschitz (fun z : S => dist z o) (ann_rad o)
      (t j) D (ht j) hD₀ (g j) (gb j) _ x y
    intro p q hp hq
    rw [← dist_eq_norm]
    exact (gp j p q hp hq).2
  let J (i : Fin 4) := {j : ℤ // j % 4 = (i.val : ℤ)}
  let A (i : Fin 4) (j : J i) (x : S) := w j.val x ≠ 0
  let H (i : Fin 4) (j : J i) (x : S) : E := F j.val x
  have uniq (i : Fin 4) (x : S) (a b : J i) (ha : A i a x) (hb : A i b x) : a = b :=
    Subtype.ext (ann_unique (a.property.trans b.property.symm) ha hb)
  let B (i : Fin 4) : S → E := annPack (A i) (H i)
  have hz (i : Fin 4) (j : J i) (x : S) (hx : ¬ A i j x) : H i j x = 0 := by
    have hw : w j.val x = 0 := by
      by_contra hn
      exact hx hn
    change w j.val x • g j.val x = 0
    rw [hw, zero_smul]
  have hB (i : Fin 4) (x y : S) : dist (B i x) (B i y) ≤ 66*D*dist x y := by
    calc
      _ ≤ 2*(33*D)*dist x y := annPack_lip (A i) (uniq i) (H i) (hz i)
        (33*D) (by positivity) (fun j p q => lip j.val p q) x y
      _ = _ := by ring
  have shared (x y : S) (hx : 0 < dist x o) (hxy : dist x o ≤ dist y o)
      (hy : dist y o ≤ 2*dist x o) : ∃ i, dist x y ≤ dist (B i x) (B i y) := by
    obtain ⟨j,hj,hj'⟩ := ann_dyadic (dist x o) hx
    change t j ≤ dist x o at hj
    change dist x o < 2*t j at hj'
    have core (z : S) (h : t j ≤ dist z o) (h' : dist z o ≤ 4*t j) : w j z = 1 :=
      annWeight_core ((le_div_iff₀ (ht j)).mpr (by simpa using h)) ((div_le_iff₀ (ht j)).mpr h')
    have wx := core x hj (by linarith [ht j])
    have wy := core y (hj.trans hxy) (by linarith)
    let i : Fin 4 := ⟨(j%4).toNat, by omega⟩
    let l : J i := ⟨j, by change j % 4 = ((j%4).toNat : ℤ); omega⟩
    have pack (z : S) (hw : w j z = 1) : B i z = g j z := by
      have ha : A i l z := by change w j z ≠ 0; simp [hw]
      calc
        B i z = H i l z := annPack_eq (uniq i) (H i) ha
        _ = g j z := by change w j z • g j z = _; rw [hw, one_smul]
    refine ⟨i, ?_⟩
    rw [pack x wx, pack y wy]
    exact (gp j x y (annWeight_support (show w j x ≠ 0 by simp [wx]))
      (annWeight_support (show w j y ≠ 0 by simp [wy]))).1
  obtain ⟨f,hf⟩ := ann_assemble o (66*D) (by linarith) B hB shared
  exact ann_to_euclid (4*k+1)
    (by simp [E, Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_comm]) (66*D) f hf



end Problem
