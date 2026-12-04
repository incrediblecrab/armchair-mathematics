```lean
open Set Metric Complex
open scoped Topology

noncomputable def rightSampleNewton : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], _, _ => 0
  | t :: ts, f, z =>
      f t + (z - t) * rightSampleNewton ts (fun u => (f u - f t) / (u - t)) z

-- The nodes may all lie to the right of Re = 1: for a right-strip center c,
-- one can take distinct rational real shifts of c between 1 and 2.
theorem xi_newton_extrapolation (c : ℂ) (ts : List ℂ) (hd : ts.Nodup)
    (ht : ∀ t ∈ ts, dist t c ≤ 2) {M : ℝ}
    (hM : ∀ w ∈ closedBall c 16, ‖cayleyFilledXi w‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall c 1) :
    ‖cayleyFilledXi z - rightSampleNewton ts cayleyFilledXi z‖ ≤
      M * (3 / 7 : ℝ) ^ ts.length := by
  classical
  have extN : ∀ (L : List ℂ) (f g : ℂ → ℂ), (∀ x ∈ L, f x = g x) →
      rightSampleNewton L f z = rightSampleNewton L g z := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons t T ih =>
      intro f g he
      have h := he t (by simp)
      have h' := ih (fun x => (f x - f t) / (x - t))
        (fun x => (g x - g t) / (x - t)) (fun x hx => by
          rw [he x (List.mem_cons_of_mem _ hx), h])
      simp only [rightSampleNewton]
      rw [h', h]
  have estimate : ∀ (L : List ℂ), L.Nodup → (∀ t ∈ L, dist t c ≤ 2) →
      ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      ∀ B : ℝ, (∀ w ∈ closedBall c 16, ‖f w‖ ≤ B) →
        ‖f z - rightSampleNewton L f z‖ ≤ B * (3 / 7 : ℝ) ^ L.length := by
    intro L
    induction L with
    | nil =>
      intro _ _ f _ B hB
      simpa only [rightSampleNewton, sub_zero, List.length_nil, pow_zero, mul_one] using
        hB z (mem_closedBall.mpr ((mem_closedBall.mp hz).trans (by norm_num)))
    | cons t T ih =>
      intro hnod hnear f hf B hB
      obtain ⟨hnt, hnd⟩ := List.nodup_cons.mp hnod
      have ht₂ := hnear t (by simp)
      have htB := hB t (mem_closedBall.mpr (ht₂.trans (by norm_num)))
      have hB₀ : 0 ≤ B := (norm_nonneg _).trans htB
      let g := dslope f t
      have hgn (w : ℂ) (hw : w ≠ t) : g w = (f w - f t) / (w - t) := by
        simp [g, dslope, slope, hw, Ne.symm hw, div_eq_mul_inv, smul_eq_mul, mul_comm]
      have hg : Differentiable ℂ g := by
        change Differentiable ℂ (dslope f t)
        have hu : (Set.univ : Set ℂ) ∈ 𝓝 t := Filter.univ_mem
        have hfu : DifferentiableOn ℂ f Set.univ := hf.differentiableOn
        first
        | exact hf.dslope t
        | exact hf.dslope
        | exact differentiableOn_univ.mp ((differentiableOn_dslope hu).2 hfu)
        | exact differentiableOn_univ.mp (hfu.dslope hu)
        | exact differentiableOn_univ.mp (differentiableOn_dslope hu hfu)
        | exact differentiableOn_univ.mp (by exact?)
        | exact?
      have hid (w : ℂ) : f w - f t = (w - t) * g w := by
        by_cases hw : w = t
        · simp [hw]
        · rw [hgn w hw]
          field_simp [sub_ne_zero.mpr hw]
      have hbdy : ∀ w ∈ frontier (closedBall c 16), ‖g w‖ ≤ B / 7 := by
        intro w hw
        have hcl : w ∈ closedBall c 16 := by
          simpa only [isClosed_closedBall.closure_eq] using hw.1
        have hrad : dist w c = 16 := by
          refine le_antisymm (mem_closedBall.mp hcl) (le_of_not_gt ?_)
          intro hlt
          apply hw.2
          apply interior_mono (ball_subset_closedBall : ball c 16 ⊆ closedBall c 16)
          rwa [isOpen_ball.interior_eq, mem_ball]
        have hdist : 14 ≤ dist w t := by linarith [dist_triangle w t c]
        have hwt : w ≠ t := by rintro rfl; simp at hdist
        rw [dist_eq_norm] at hdist
        rw [hgn w hwt, norm_div, div_le_iff₀ (by linarith : 0 < ‖w - t‖)]
        have hdiff : ‖f w - f t‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans (by linarith [hB w hcl])
        nlinarith only [hdiff, mul_nonneg hB₀ (sub_nonneg.mpr hdist)]
      have hdc : DiffContOnCl ℂ g (closedBall c 16) :=
        ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
      have hgB (w : ℂ) (hw : w ∈ closedBall c 16) : ‖g w‖ ≤ B / 7 :=
        Complex.norm_le_of_forall_mem_frontier_norm_le
          (isBounded_closedBall : Bornology.IsBounded (closedBall c 16))
          hdc hbdy (subset_closure hw)
      have hrest := ih hnd (fun u hu => hnear u (List.mem_cons_of_mem _ hu)) g hg (B / 7) hgB
      have hreplace := extN T (fun u => (f u - f t) / (u - t)) g
        (fun u hu => (hgn u (fun he => hnt (he ▸ hu))).symm)
      have hval : f z - rightSampleNewton (t :: T) f z =
          (z - t) * (g z - rightSampleNewton T g z) := by
        simp only [rightSampleNewton, hreplace]
        linear_combination hid z
      have hz₃ : ‖z - t‖ ≤ 3 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle z c t, dist_comm c t, mem_closedBall.mp hz]
      rw [hval, norm_mul]
      calc
        _ ≤ 3 * ((B / 7) * (3 / 7 : ℝ) ^ T.length) :=
          mul_le_mul hz₃ hrest (norm_nonneg _) (by norm_num)
        _ = _ := by rw [List.length_cons, pow_succ]; ring
  exact estimate ts hd ht cayleyFilledXi cayleyFilledXi_entire M hM
```
