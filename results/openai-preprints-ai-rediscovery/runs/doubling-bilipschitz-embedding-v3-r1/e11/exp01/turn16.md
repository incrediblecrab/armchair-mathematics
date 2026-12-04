```lean
namespace DemandCuts

private noncomputable def digitPrefix {X T : Type*} [DecidableEq T]
    (h : ℝ) (col : ℕ → X → T) : ℕ → T → X → ℝ
  | 0, _, _ => 0
  | i+1, t, x => digitPrefix h col i t x + if col i x = t then (4:ℝ)^i*h else 0

theorem hierarchy_detectors {X T : Type*} [MetricSpace X]
    (N : ℕ) (h : ℝ) (hh : 0 < h) (col : ℕ → X → T)
    (splitLevel : ∀ x y, x ≠ y → ∃ m < N,
      (4:ℝ)^m*h ≤ dist x y ∧ dist x y ≤ 648*((4:ℝ)^m*h) ∧
      col m x ≠ col m y ∧ ∀ i, m < i → i < N → col i x = col i y) :
    ∃ G : T → X → ℝ, (∀ t x y, dist (G t x) (G t y) ≤ dist x y) ∧
      ∀ x y, x ≠ y → ∃ t, dist x y / 1296 ≤ dist (G t x) (G t y) := by
  classical
  let W (i : ℕ) := (4:ℝ)^i*h
  have pos (i : ℕ) : 0 ≤ W i := by dsimp [W]; positivity
  have succW (i : ℕ) : W (i+1) = 4*W i := by simp only [W, pow_succ]; ring
  let F := digitPrefix h col
  have step (i : ℕ) (t : T) (x : X) :
      F (i+1) t x = F i t x + if col i x = t then W i else 0 := rfl
  have bounds (i : ℕ) (t : T) (x : X) : 0 ≤ F i t x ∧ F i t x ≤ W i / 3 := by
    induction i with
    | zero =>
      change 0 ≤ (0:ℝ) ∧ 0 ≤ W 0 / 3
      exact ⟨le_rfl, by linarith [pos 0]⟩
    | succ i ih =>
      rw [step, succW]
      split_ifs <;> constructor <;> linarith [pos i, ih.1, ih.2]
  have cancel (t : T) (x y : X) (k n : ℕ) (hk : k ≤ n)
      (he : ∀ i, k ≤ i → i < n → col i x = col i y) :
      F n t x - F n t y = F k t x - F k t y := by
    induction n with
    | zero => have H : k = 0 := by omega
              rw [H]
    | succ n ih =>
      by_cases hk' : k = n+1
      · rw [hk']
      · have hk'' : k ≤ n := by omega
        have H := ih hk'' (fun i hi hi' => he i hi (by omega))
        rw [step, step, he n hk'' (by omega)]
        linarith only [H]
  let G (t : T) (x : X) := (3/4:ℝ) * F N t x
  have diff (t : T) (x y : X) :
      dist (G t x) (G t y) = (3/4:ℝ) * |F N t x - F N t y| := by
    simp only [G, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
  refine ⟨G, ?_, ?_⟩
  · intro t x y
    by_cases hxy : x = y
    · simp [hxy]
    obtain ⟨m, hm, hlo, _, _, he⟩ := splitLevel x y hxy
    change W m ≤ dist x y at hlo
    rw [diff, cancel t x y (m+1) N hm (fun i hi hi' => he i hi hi')]
    obtain ⟨lx, ux⟩ := bounds (m+1) t x
    obtain ⟨ly, uy⟩ := bounds (m+1) t y
    rw [succW] at ux uy
    have H : |F (m+1) t x - F (m+1) t y| ≤ 4*W m/3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro x y hxy
    obtain ⟨m, hm, _, hup, hcol, he⟩ := splitLevel x y hxy
    change dist x y ≤ 648*W m at hup
    refine ⟨col m x, ?_⟩
    rw [diff, cancel (col m x) x y (m+1) N hm (fun i hi hi' => he i hi hi'), step, step]
    simp only [if_neg hcol.symm, add_zero, ↓reduceIte]
    have H := le_abs_self (F m (col m x) x + W m - F m (col m x) y)
    linarith only [H, (bounds m (col m x) x).1, (bounds m (col m x) y).2, hup]

theorem split_of_nested_parts {X V T : Type*} [MetricSpace X]
    (N : ℕ) (h : ℝ) (part : ℕ → X → V) (col : ℕ → X → T)
    (base : Function.Injective (part 0)) (top : ∀ x y, part N x = part N y)
    (nested : ∀ i j, i ≤ j → ∀ x y, part i x = part i y → part j x = part j y)
    (sibling : ∀ i x y, part (i+1) x = part (i+1) y →
      (col i x = col i y ↔ part i x = part i y))
    (near : ∀ i x y, dist x y < (4:ℝ)^i*h → part i x = part i y)
    (diam : ∀ i x y, part (i+1) x = part (i+1) y → dist x y ≤ 648*((4:ℝ)^i*h)) :
    ∀ x y, x ≠ y → ∃ m < N,
      (4:ℝ)^m*h ≤ dist x y ∧ dist x y ≤ 648*((4:ℝ)^m*h) ∧
      col m x ≠ col m y ∧ ∀ i, m < i → i < N → col i x = col i y := by
  classical
  intro x y hxy
  have H : ∃ j, part j x = part j y := ⟨N, top x y⟩
  have hit := Nat.find_spec H
  have leN := Nat.find_min' H (top x y)
  cases eqj : Nat.find H with
  | zero =>
    rw [eqj] at hit
    exact (hxy (base hit)).elim
  | succ m =>
    rw [eqj] at hit leN
    have miss : part m x ≠ part m y := by
      intro hm
      have hh := Nat.find_min' H hm
      omega
    refine ⟨m, by omega, le_of_not_gt (fun hl => miss (near m x y hl)),
      diam m x y hit, fun he => miss ((sibling m x y hit).mp he), ?_⟩
    intro i hi _
    exact (sibling i x y (nested _ _ (by omega) x y hit)).mpr
      (nested _ _ hi x y hit)

end DemandCuts
```
