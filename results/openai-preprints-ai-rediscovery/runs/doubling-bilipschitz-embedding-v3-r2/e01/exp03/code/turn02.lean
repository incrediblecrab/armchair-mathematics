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

#check exists_mem_Ico_zpow₀
#check LinearEquiv.ofFinrankEq
#check LinearEquiv.toContinuousLinearEquiv
#check ContinuousLinearMap.le_opNorm
#check Module.finrank_prod
#check Module.finrank_pi
#check dist_pi_le_iff
#check dist_le_pi_dist



end Problem
