```lean
-- Test whether sharing transverse directions BETWEEN different chords helps.
-- Only impose freshness along each individual root-to-leaf path.
noncomputable def transverseAvg (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, t => f t
  | n+1, t => (transverseAvg f n (false :: t) + transverseAvg f n (true :: t))/2

def transverseAxes {E : Type*} (u : List Bool → E) : List Bool → List E
  | [] => []
  | _ :: t => u t :: transverseAxes u t

noncomputable def transverseResidual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : List Bool → E) (w : E) : List Bool → E
  | [] => w
  | _ :: t =>
    let v := transverseResidual u w t
    v - (inner ℝ (u t) v) • u t

theorem transverse_ancestral_variance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (p u : List Bool → E)
    (a : List Bool → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hzero : p [] = 0)
    (hm : ∀ t : List Bool, t.length < n → p (false :: t) = p t - a t • u t)
    (hp : ∀ t : List Bool, t.length < n → p (true :: t) = p t + a t • u t)
    (hu : ∀ t : List Bool, t.length < n → ‖u t‖^2 = 1)
    (ha : ∀ t : List Bool, t.length < n → (a t)^2 ≤ A)
    (hort : ∀ t : List Bool, t.length < n →
      ∀ x ∈ transverseAxes u t, inner ℝ (u t) x = 0)
    (w : E) :
    transverseAvg (fun t => (inner ℝ w (p t))^2) n [] ≤ A*‖w‖^2 := by
  have preserve (t : List Bool) (v : E)
      (hv : ∀ x ∈ transverseAxes u t, inner ℝ v x = 0) :
      inner ℝ v (transverseResidual u w t) = inner ℝ v w := by
    induction t with
    | nil => rfl
    | cons b t ih =>
      have h0 := hv (u t) (by simp [transverseAxes])
      simp only [transverseResidual, inner_sub_right, real_inner_smul_right,
        h0, mul_zero, sub_zero]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
  have proj (v e : E) (he : ‖e‖^2 = 1) :
      ‖v - (inner ℝ e v) • e‖^2 = ‖v‖^2 - (inner ℝ e v)^2 := by
    have swap : inner ℝ v e = inner ℝ e v := by apply real_inner_comm
    conv_lhs => rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, swap, he]
    ring
  have bound (d : ℕ) (t : List Bool) (ht : t.length + d ≤ n) :
      transverseAvg (fun l => (inner ℝ w (p l))^2) d t ≤
        (inner ℝ w (p t))^2 + A*‖transverseResidual u w t‖^2 := by
    induction d generalizing t with
    | zero => exact le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _))
    | succ d ih =>
      have ht' : t.length < n := by omega
      have hlen (b : Bool) : (b::t).length + d ≤ n := by
        simp only [List.length_cons]; omega
      have h₁ := ih (false :: t) (hlen false)
      have h₂ := ih (true :: t) (hlen true)
      have hdot : inner ℝ (u t) (transverseResidual u w t) = inner ℝ w (u t) :=
        (preserve t (u t) (hort t ht')).trans (by apply real_inner_comm)
      have hpy := proj (transverseResidual u w t) (u t) (hu t ht')
      rw [hdot] at hpy
      simp only [hm t ht', hp t ht', transverseResidual, inner_sub_right,
        inner_add_right, real_inner_smul_right, hdot, hpy] at h₁ h₂
      rw [transverseAvg]
      nlinarith only [h₁, h₂,
        mul_le_mul_of_nonneg_right (ha t ht') (sq_nonneg (inner ℝ w (u t)))]
  simpa [hzero, transverseResidual] using bound n [] (by simp)

theorem transverse_cap_probe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p z : E} {R : ℝ} (hR : 0 < R)
    (hp : ‖p‖ = R) (hz : dist p z < 3*R/4) :
    R/2 ≤ inner ℝ (‖z‖⁻¹ • z) p := by
  have hn : 0 < ‖z‖ := by
    by_contra! h
    have hzero := norm_eq_zero.mp (le_antisymm h (norm_nonneg z))
    subst z
    rw [dist_zero_right, hp] at hz
    linarith
  have swap : inner ℝ p z = inner ℝ z p := by apply real_inner_comm
  have heq : dist p z ^ 2 = R^2 + ‖z‖^2 - 2*inner ℝ z p := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hp, swap]
    ring
  have hd := pow_le_pow_left₀ dist_nonneg hz.le 2
  rw [heq] at hd
  rw [real_inner_smul_left]
  calc
    R/2 ≤ (inner ℝ z p)/‖z‖ := (le_div_iff₀ hn).2 (by
      nlinarith only [hd, sq_nonneg (‖z‖-R/2), sq_nonneg R])
    _ = _ := by ring

-- A 3R-ball contains the whole R-sphere if centred at any leaf.
-- Two intrinsic doubling covers therefore furnish such C with card ≤ b².
theorem transverse_ancestral_cover_cost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) (p : List Bool → E)
    (C : Finset E) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hradius : ∀ t : List Bool, t.length = n → ‖p t‖ = R)
    (hcover : ∀ t : List Bool, t.length = n → ∃ z ∈ C, dist (p t) z < 3*R/4)
    (hvar : ∀ w : E,
      transverseAvg (fun t => (inner ℝ w (p t))^2) n [] ≤ A*‖w‖^2) :
    R^2 ≤ 4*(C.card : ℝ)*A := by
  classical
  let F (z : E) (t : List Bool) := (inner ℝ (‖z‖⁻¹ • z) (p t))^2
  have lower (d : ℕ) (t : List Bool) (ht : t.length + d = n) :
      (R/2)^2 ≤ ∑ z ∈ C, transverseAvg (F z) d t := by
    induction d generalizing t with
    | zero =>
      have ht' : t.length = n := by simpa using ht
      obtain ⟨z, hz, hd⟩ := hcover t ht'
      have h := transverse_cap_probe hR (hradius t ht') hd
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ R/2) h 2).trans
        (Finset.single_le_sum (f := fun y => F y t) (fun y _ => sq_nonneg _) hz)
    | succ d ih =>
      have hlen (b : Bool) : (b::t).length + d = n := by
        simp only [List.length_cons]; omega
      have h₁ := ih (false :: t) (hlen false)
      have h₂ := ih (true :: t) (hlen true)
      simp only [transverseAvg, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      linarith only [h₁, h₂]
  have upper (z : E) : transverseAvg (F z) n [] ≤ A := by
    have hn : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
      by_cases hz : z = 0
      · simp [hz]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hpos.ne']
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact (hvar _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq hA])
  have h : (R/2)^2 ≤ (C.card : ℝ)*A := calc
    _ ≤ _ := lower n [] (by simp)
    _ ≤ ∑ _z ∈ C, A := Finset.sum_le_sum (fun z _ => upper z)
    _ = _ := by simp
  nlinarith only [h]
```
