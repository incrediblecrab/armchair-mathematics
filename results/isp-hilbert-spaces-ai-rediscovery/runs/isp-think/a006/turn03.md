```lean
theorem hyperinvariant_of_tangent_shell_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : H →L[ℂ] H) (hQ : Q ≠ 0) (x : H) (hx : x ≠ 0)
    (f : H →L[ℂ] ℂ) (hf : f ≠ 0) (k : ℕ)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 0 < l ∧
      ∀ i j : ℕ, i + j = k * l →
        ‖f.comp (((1 : H →L[ℂ] H) - Q) ^ i)‖ ^ 2 *
          ‖(((1 : H →L[ℂ] H) + Q) ^ j) x‖ ^ 2 ≤ ε * (l : ℝ) ^ k) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ C : H →L[ℂ] H, Commute C Q → ∀ y ∈ M, C y ∈ M := by
  have comm_apply (C : H →L[ℂ] H) (hC : Commute C Q) (z : H) :
      C (Q z) = Q (C z) := congrArg (fun V : H →L[ℂ] H => V z) hC.eq
  by_cases hk : LinearMap.ker Q.toLinearMap = ⊥
  swap
  · refine ⟨LinearMap.ker Q.toLinearMap, Q.isClosed_ker, hk, ?_, ?_⟩
    · intro he
      apply hQ
      apply ContinuousLinearMap.ext
      intro z
      have hz : z ∈ LinearMap.ker Q.toLinearMap := by rw [he]; trivial
      exact hz
    · intro C hC z hz
      change Q z = 0 at hz
      change Q (C z) = 0
      rw [← comm_apply C hC, hz, map_zero]
  have hone (z : H) : (1 : H →L[ℂ] H) z = z := rfl
  have hseed (n : ℕ) : (Q ^ n) x ≠ 0 := by
    induction n with
    | zero => simpa only [pow_zero, hone] using hx
    | succ n ih =>
      rw [pow_succ']
      intro hz
      have hm : (Q ^ n) x ∈ LinearMap.ker Q.toLinearMap := hz
      rw [hk] at hm
      exact ih (by simpa using hm)
  have prod_comm (U V : H →L[ℂ] H) (hU : Commute U Q) (hV : Commute V Q) :
      Commute (U * V) Q := by
    change (U * V) * Q = Q * (U * V)
    calc
      _ = U * (Q * V) := (mul_assoc ..).trans (congrArg (U * ·) hV.eq)
      _ = (U * Q) * V := (mul_assoc ..).symm
      _ = (Q * U) * V := congrArg (· * V) hU.eq
      _ = _ := mul_assoc ..
  let A : H →L[ℂ] H := 1 - Q
  let B : H →L[ℂ] H := 1 + Q
  let m (i j : ℕ) (C : H →L[ℂ] H) := (f.comp (A ^ i)) (C ((B ^ j) x))
  have left_step (i j : ℕ) (C : H →L[ℂ] H) :
      m (i + 1) j C = m i j C - m i j (Q * C) := by
    simp only [m, ContinuousLinearMap.comp_apply, pow_succ A i]
    change f ((A ^ i) (C ((B ^ j) x) - Q (C ((B ^ j) x)))) =
      f ((A ^ i) (C ((B ^ j) x))) - f ((A ^ i) (Q (C ((B ^ j) x))))
    simp only [map_sub]
  have right_step (i j : ℕ) (C : H →L[ℂ] H) (hC : Commute C Q) :
      m i (j + 1) C = m i j C + m i j (Q * C) := by
    simp only [m, ContinuousLinearMap.comp_apply, pow_succ' B j]
    change f ((A ^ i) (C ((B ^ j) x + Q ((B ^ j) x)))) =
      f ((A ^ i) (C ((B ^ j) x))) + f ((A ^ i) (Q (C ((B ^ j) x))))
    simp only [map_add, comm_apply C hC]
  have par (z w : ℂ) :
      ‖z - w‖ ^ 2 + ‖z + w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  -- One block controls one difference; the variance gain is linear in its length.
  have block (C : H →L[ℂ] H) (hC : Commute C Q) (s i j : ℕ) (R : ℝ)
      (hb : ∀ u v : ℕ, u + v = s → ‖m (i + u) (j + v) C‖ ^ 2 ≤ R) :
      ‖m i j C‖ ^ 2 + (s : ℝ) * ‖m i j (Q * C)‖ ^ 2 ≤ R := by
    induction s generalizing i j R with
    | zero => simpa using hb 0 0 rfl
    | succ s ih =>
      have hl := ih (i + 1) j R (by
        intro u v huv
        simpa only [Nat.add_assoc] using hb (1 + u) v (by omega))
      have hr := ih i (j + 1) R (by
        intro u v huv
        simpa only [Nat.add_assoc] using hb u (1 + v) (by omega))
      rw [left_step i j C, left_step i j (Q * C)] at hl
      rw [right_step i j C hC,
        right_step i j (Q * C) (prod_comm Q C (Commute.refl Q) hC)] at hr
      have h₁ := par (m i j C) (m i j (Q * C))
      have h₂ := congrArg (fun t : ℝ => (s : ℝ) * t)
        (par (m i j (Q * C)) (m i j (Q * (Q * C))))
      rw [Nat.cast_succ]
      nlinarith only [hl, hr, h₁, h₂,
        mul_nonneg (Nat.cast_nonneg s : 0 ≤ (s : ℝ)) (sq_nonneg ‖m i j (Q * (Q * C))‖)]
  have blocks (l : ℕ) (hl : 0 < l) (r : ℕ) (C : H →L[ℂ] H) (hC : Commute C Q)
      (i j : ℕ) (R : ℝ)
      (hb : ∀ u v : ℕ, u + v = r * l → ‖m (i + u) (j + v) C‖ ^ 2 ≤ R) :
      (l : ℝ) ^ r * ‖m i j ((Q ^ r) * C)‖ ^ 2 ≤ R := by
    have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
    induction r generalizing C i j R with
    | zero => simpa using hb 0 0 (by simp)
    | succ r ih =>
      have hinner (u v : ℕ) (huv : u + v = r * l) :
          ‖m (i + u) (j + v) (Q * C)‖ ^ 2 ≤ R / l := by
        apply (le_div_iff₀ hl').mpr
        have h := block C hC l (i + u) (j + v) R (by
          intro a b hab
          have he : u + a + (v + b) = (r + 1) * l := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          simpa only [Nat.add_assoc] using hb (u + a) (v + b) he)
        nlinarith only [h, sq_nonneg ‖m (i + u) (j + v) C‖]
      have h := (le_div_iff₀ hl').mp
        (ih (Q * C) (prod_comm Q C (Commute.refl Q) hC) i j (R / l) hinner)
      rw [pow_succ (l : ℝ) r, pow_succ Q r, mul_assoc (Q ^ r) Q C]
      nlinarith only [h]
  have vanish (C : H →L[ℂ] H) (hC : Commute C Q) : f (C ((Q ^ k) x)) = 0 := by
    have hbase : m 0 0 ((Q ^ k) * C) = f (C ((Q ^ k) x)) := by
      simp only [m, pow_zero, ContinuousLinearMap.comp_apply, hone]
      exact congrArg (fun V : H →L[ℂ] H => f (V x)) (hC.pow_right k).eq.symm
    by_contra hn
    let d := ‖m 0 0 ((Q ^ k) * C)‖ ^ 2
    have hd : 0 < d := by
      dsimp only [d]
      rw [hbase]
      exact pow_pos (norm_pos_iff.mpr hn) 2
    let L := ‖C‖ ^ 2 + 1
    have hL : 0 < L := by dsimp [L]; positivity
    let ε := d / (2 * L)
    have hε : 0 < ε := div_pos hd (by positivity)
    obtain ⟨l, hl, hs⟩ := hgap ε hε
    have h := blocks l hl k C hC 0 0 ((ε * (l : ℝ) ^ k) * L) (by
      intro i j hij
      simp only [Nat.zero_add]
      have hnorm : ‖m i j C‖ ≤ (‖f.comp (A ^ i)‖ * ‖(B ^ j) x‖) * ‖C‖ := calc
        _ ≤ ‖f.comp (A ^ i)‖ * ‖C ((B ^ j) x)‖ := (f.comp (A ^ i)).le_opNorm _
        _ ≤ ‖f.comp (A ^ i)‖ * (‖C‖ * ‖(B ^ j) x‖) :=
          mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
      calc
        _ ≤ ((‖f.comp (A ^ i)‖ * ‖(B ^ j) x‖) * ‖C‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (‖f.comp (A ^ i)‖ ^ 2 * ‖(B ^ j) x‖ ^ 2) * ‖C‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul (hs i j hij) (by dsimp [L]; linarith)
          (sq_nonneg _) (mul_nonneg hε.le (by positivity)))
    change (l : ℝ) ^ k * d ≤ (ε * (l : ℝ) ^ k) * L at h
    have he : (ε * (l : ℝ) ^ k) * L = (l : ℝ) ^ k * d / 2 := by
      dsimp only [ε]
      field_simp [hL.ne'] <;> ring
    rw [he] at h
    have hp : 0 < (l : ℝ) ^ k := pow_pos (by exact_mod_cast hl) _
    linarith only [h, mul_pos hp hd]
  let M : Submodule ℂ H :=
    { carrier := {z | ∀ C : H →L[ℂ] H, Commute C Q → f (C z) = 0}
      zero_mem' := fun C _ => by simp
      add_mem' := by
        intro u v hu hv C hC
        simp only [map_add, hu C hC, hv C hC, add_zero]
      smul_mem' := by
        intro a u hu C hC
        simp only [map_smul, hu C hC, smul_zero] }
  have hw : (Q ^ k) x ∈ M := vanish
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · change IsClosed {z : H | ∀ C : H →L[ℂ] H, Commute C Q → f (C z) = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun C => isClosed_iInter fun _ =>
      isClosed_eq (f.continuous.comp C.continuous) continuous_const
  · intro he
    rw [he] at hw
    exact hseed k (by simpa using hw)
  · intro he
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    have hz : z ∈ M := by rw [he]; trivial
    exact hz 1 (Commute.one_left Q)
  · intro C hC y hy V hV
    exact hy (V * C) (prod_comm V C hV hC)
```
