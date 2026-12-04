```lean
theorem hyperinvariant_of_tangent_power_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (x : H) (hx : x ≠ 0)
    (f : H →L[ℂ] ℂ) (hf : f ≠ 0)
    (D : ℝ) (hD : ∀ j : ℕ, ‖f.comp (B ^ j)‖ ≤ D)
    (c : ℂ) (hc : ‖c‖ < 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ‖(((1 : H →L[ℂ] H) - c • B) ^ n) x‖ < ε * (1 - ‖c‖) ^ n) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      x ∈ M ∧ M ≤ LinearMap.ker f.toLinearMap ∧
      ∀ C : H →L[ℂ] H, Commute C B → ∀ y ∈ M, C y ∈ M := by
  let A : H →L[ℂ] H := 1 - c • B
  let G (g : H →L[ℂ] ℂ) : Prop :=
    ∃ L : ℝ, 0 < L ∧ ∀ (j : ℕ) (z : H), ‖g ((B ^ j) z)‖ ≤ L * ‖z‖
  have hfG : G f := by
    have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    refine ⟨D + 1, by linarith, fun j z => ?_⟩
    exact ((f.comp (B ^ j)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((hD j).trans (by linarith)) (norm_nonneg z))
  let M : Submodule ℂ H :=
    { carrier := {z | ∀ g : H →L[ℂ] ℂ, G g → g z = 0}
      zero_mem' := fun g _ => map_zero g
      add_mem' := by
        intro u v hu hv g hg
        rw [map_add, hu g hg, hv g hg, add_zero]
      smul_mem' := by
        intro a u hu g hg
        rw [map_smul, hu g hg, smul_zero] }
  have hclosed : IsClosed (M : Set H) := by
    change IsClosed {z : H | ∀ g : H →L[ℂ] ℂ, G g → g z = 0}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq g.continuous continuous_const
  have hxM : x ∈ M := by
    intro g hg
    obtain ⟨L, hL, hbound⟩ := hg
    -- In this orbit seminorm B is contractive, even if its powers are unbounded.
    let p (z : H) : ℝ := sSup (Set.range fun j : ℕ => ‖g ((B ^ j) z)‖)
    have hb (z : H) : BddAbove (Set.range fun j : ℕ => ‖g ((B ^ j) z)‖) := by
      refine ⟨L * ‖z‖, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hbound j z
    have hp (z : H) (j : ℕ) : ‖g ((B ^ j) z)‖ ≤ p z :=
      le_csSup (hb z) ⟨j, rfl⟩
    have hupper (z : H) : p z ≤ L * ‖z‖ := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨j, rfl⟩
      exact hbound j z
    have hstep (z : H) : (1 - ‖c‖) * p z ≤ p (A z) := by
      have h : p z ≤ p (A z) + ‖c‖ * p z := by
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨j, rfl⟩
        have he : g ((B ^ j) z) =
            g ((B ^ j) (A z)) + c * g ((B ^ (j + 1)) z) := by
          rw [pow_succ]
          change _ = g ((B ^ j) (z - c • B z)) + c * g ((B ^ j) (B z))
          simp [smul_eq_mul]
        calc
          ‖g ((B ^ j) z)‖ =
              ‖g ((B ^ j) (A z)) + c * g ((B ^ (j + 1)) z)‖ := congrArg norm he
          _ ≤ ‖g ((B ^ j) (A z))‖ + ‖c * g ((B ^ (j + 1)) z)‖ := norm_add_le _ _
          _ ≤ p (A z) + ‖c‖ * p z := by
            rw [norm_mul]
            exact add_le_add (hp (A z) j)
              (mul_le_mul_of_nonneg_left (hp z (j + 1)) (norm_nonneg c))
      linarith
    have hpow (n : ℕ) : (1 - ‖c‖) ^ n * p x ≤ p ((A ^ n) x) := by
      induction n with
      | zero => simpa only [pow_zero, one_mul] using (le_rfl : p x ≤ p x)
      | succ n ih =>
        calc
          (1 - ‖c‖) ^ (n + 1) * p x = (1 - ‖c‖) * ((1 - ‖c‖) ^ n * p x) := by
            rw [pow_succ', mul_assoc]
          _ ≤ (1 - ‖c‖) * p ((A ^ n) x) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hc.le)
          _ ≤ p ((A ^ (n + 1)) x) := by
            rw [pow_succ' A n]
            exact hstep _
    by_contra hne
    obtain ⟨n, hn⟩ := hsmall (‖g x‖ / L) (div_pos (norm_pos_iff.mpr hne) hL)
    change ‖(A ^ n) x‖ < ‖g x‖ / L * (1 - ‖c‖) ^ n at hn
    have hlt : L * ‖(A ^ n) x‖ < (1 - ‖c‖) ^ n * ‖g x‖ := calc
      _ < L * (‖g x‖ / L * (1 - ‖c‖) ^ n) := mul_lt_mul_of_pos_left hn hL
      _ = _ := by field_simp [hL.ne'] <;> ring
    apply hlt.not_ge
    calc
      (1 - ‖c‖) ^ n * ‖g x‖ ≤ (1 - ‖c‖) ^ n * p x :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_zero] using hp x 0)
          (pow_nonneg (sub_nonneg.mpr hc.le) n)
      _ ≤ p ((A ^ n) x) := hpow n
      _ ≤ L * ‖(A ^ n) x‖ := hupper _
  refine ⟨M, hclosed, ?_, ?_, hxM, fun z hz => hz f hfG, ?_⟩
  · intro he
    rw [he] at hxM
    exact hx (by simpa using hxM)
  · intro he
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    have hz : z ∈ M := by rw [he]; trivial
    exact hz f hfG
  · intro C hC y hy g hg
    apply hy (g.comp C)
    obtain ⟨L, hL, hbound⟩ := hg
    refine ⟨L * ‖C‖ + 1, by positivity, fun j z => ?_⟩
    have he : C ((B ^ j) z) = (B ^ j) (C z) :=
      congrArg (fun V : H →L[ℂ] H => V z) (hC.pow_right j).eq
    change ‖g (C ((B ^ j) z))‖ ≤ _
    rw [he]
    calc
      ‖g ((B ^ j) (C z))‖ ≤ L * ‖C z‖ := hbound j (C z)
      _ ≤ L * (‖C‖ * ‖z‖) := mul_le_mul_of_nonneg_left (C.le_opNorm z) hL.le
      _ ≤ (L * ‖C‖ + 1) * ‖z‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
```
