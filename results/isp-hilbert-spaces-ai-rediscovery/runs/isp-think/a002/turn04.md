```lean
theorem eigenfunctional_of_surjective_commutant_evaluation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤)
    (htransfer : ∀ x : H, ∃ B : H →L[ℂ] H,
      B u = x ∧ ∀ z : H, B (T z) = T (B z))
    (c : ℂ) (hc : c ∈ spectrum ℂ T) :
    ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ ∀ v : H, f (T v) = c * f v := by
  classical
  apply (proper_linear_seed_iff_normalized_eigenfunctional T u hu c).mp
  intro hall
  let Z : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {A | ∀ B : H →L[ℂ] H, (∀ v : H, B (T v) = T (B v)) →
        ∀ v : H, A (B v) = B (A v)}
      zero_mem' := by intro B _ v; simp
      add_mem' := by
        intro A D hA hD B hB v
        change A (B v) + D (B v) = B (A v + D v)
        rw [hA B hB, hD B hB, map_add]
      smul_mem' := by
        intro s A hA B hB v
        change s • A (B v) = B (s • A v)
        rw [hA B hB, map_smul] }
  have h1 : (1 : H →L[ℂ] H) ∈ Z := fun _ _ _ => rfl
  have hT : T ∈ Z := fun B hB v => (hB v).symm
  have hmul {A D : H →L[ℂ] H} (hA : A ∈ Z) (hD : D ∈ Z) : A * D ∈ Z := by
    intro B hB v
    change A (D (B v)) = B (A (D v))
    rw [hD B hB, hA B hB]
  have hpowZ (n : ℕ) : (T ^ n : H →L[ℂ] H) ∈ Z := by
    induction n with
    | zero => simpa only [pow_zero] using h1
    | succ n ih => simpa only [pow_succ] using hmul ih hT
  let I := {A : H →L[ℂ] H // A ∈ Z ∧ ‖A u‖ ≤ 1}
  have hb (v : H) : ∃ K : ℝ, ∀ A : I, ‖A.val v‖ ≤ K := by
    obtain ⟨B, hBu, hB⟩ := htransfer v
    refine ⟨‖B‖, fun A => ?_⟩
    calc
      ‖A.val v‖ = ‖B (A.val u)‖ :=
        congrArg norm ((congrArg (fun z : H => A.val z) hBu.symm).trans
          (A.property.1 B hB u))
      _ ≤ ‖B‖ * ‖A.val u‖ := B.le_opNorm _
      _ ≤ ‖B‖ := by
        simpa using mul_le_mul_of_nonneg_left A.property.2 (norm_nonneg B)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ A : I, ‖A.val‖ ≤ K := by
    first
    | exact banach_steinhaus (g := fun A : I => A.val) hb
    | exact banach_steinhaus hb
    | exact?
  let r : ℝ := max K 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right K (0 : ℝ)]
  have hKr : K < r := by dsimp [r]; linarith [le_max_left K (0 : ℝ)]
  let N := T - algebraMap ℂ (H →L[ℂ] H) c
  have hn (v : H) : N v = T v - c • v := by
    simp [N, Algebra.algebraMap_eq_smul_one]
  have hN : N ∈ Z := by
    apply Z.sub_mem hT
    rw [Algebra.algebraMap_eq_smul_one]
    exact Z.smul_mem c h1
  let W := Z.map (ContinuousLinearMap.apply ℂ H (N u)).toLinearMap
  have hspan : orbitSpan T (N u) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨T ^ n, hpowZ n, ?_⟩
    change (T ^ n) (N u) = ((T : H → H)^[n]) (N u)
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg (fun z : H => T z) ih
  have hcl : u ∈ closure (orbitSpan T (N u) : Set H) := by
    change u ∈ orbitClosure T (N u)
    rw [hn u, hall]
    trivial
  have huW : u ∈ closure (W : Set H) :=
    closure_mono (show (orbitSpan T (N u) : Set H) ⊆ (W : Set H) from hspan) hcl
  obtain ⟨w, hw, hnear⟩ := Metric.mem_closure_iff.mp huW r⁻¹ (inv_pos.mpr hr)
  obtain ⟨Q, hQ, rfl⟩ := hw
  let E : H →L[ℂ] H := 1 - Q * N
  have hEu : ‖E u‖ < r⁻¹ := by
    change ‖u - Q (N u)‖ < r⁻¹
    rw [← dist_eq_norm]
    first
    | exact hnear
    | exact (dist_comm u (Q (N u))) ▸ hnear
  have hrnorm : ‖(r : ℂ)‖ = r := by
    simp [Complex.norm_real, abs_of_pos hr]
  have hscaled : ‖((r : ℂ) • E) u‖ ≤ 1 := by
    change ‖(r : ℂ) • E u‖ ≤ 1
    rw [norm_smul, hrnorm]
    exact (mul_le_mul_of_nonneg_left hEu.le hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
  let i : I := ⟨(r : ℂ) • E, Z.smul_mem _ (Z.sub_mem h1 (hmul hQ hN)), hscaled⟩
  have hbound := hK i
  change ‖(r : ℂ) • E‖ ≤ K at hbound
  rw [norm_smul, hrnorm] at hbound
  have hsmall : ‖E‖ < 1 := by
    by_contra! h
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)]
  have hunit : IsUnit (1 - E) := by
    first
    | exact isUnit_one_sub_of_norm_lt_one hsmall
    | exact NormedRing.isUnit_one_sub_of_norm_lt_one hsmall
    | exact?
  have hQN : IsUnit (Q * N) := by simpa [E] using hunit
  have heq : N * Q = Q * N := by
    ext z
    change N (Q z) = Q (N z)
    have hQT : Q (T z) = T (Q z) := hQ T (fun _ => rfl) z
    simp only [hn, map_sub, map_smul, hQT]
  have hNu : IsUnit N := by
    obtain ⟨d, hd⟩ := hQN
    let L : H →L[ℂ] H := (↑d⁻¹ : H →L[ℂ] H) * Q
    let R : H →L[ℂ] H := Q * (↑d⁻¹ : H →L[ℂ] H)
    have hL : L * N = 1 := by simp only [L, mul_assoc, ← hd, Units.inv_mul]
    have hR : N * R = 1 := by simp only [R, ← mul_assoc, heq, ← hd, Units.mul_inv]
    have hLR : L = R := calc
      L = L * (N * R) := by rw [hR, mul_one]
      _ = R := by rw [← mul_assoc, hL, one_mul]
    exact ⟨⟨N, R, hR, hLR ▸ hL⟩, rfl⟩
  change ¬ IsUnit (algebraMap ℂ (H →L[ℂ] H) c - T) at hc
  exact hc (by simpa only [N, neg_sub] using hNu.neg)
```
