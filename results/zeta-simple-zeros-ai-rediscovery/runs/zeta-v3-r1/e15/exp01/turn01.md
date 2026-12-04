```lean
namespace BoundaryPencil

open Filter Topology
noncomputable section

def pencil (a b : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * F z - Complex.I * b * deriv F z

def jet (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1) * g z + (z - r) * deriv g z

def unitFactor (a b : ℝ) (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * (z - r) * g z - Complex.I * b * jet n r g z

theorem derivative_germ {F g : ℂ → ℂ} {r : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g r)
    (hf : F =ᶠ[𝓝 r] fun z => (z-r)^(n+1) * g z) :
    deriv F =ᶠ[𝓝 r] fun z => (z-r)^n * jet n r g z := by
  apply hf.deriv.trans
  filter_upwards [hg.eventually_analyticAt] with z hz
  have ht : HasDerivAt (fun w : ℂ => w-r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  calc
    _ = _ := ((ht.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
    _ = _ := by simp [jet, pow_succ] <;> ring

theorem one_root_factor {F g : ℂ → ℂ} {r : ℂ} (a b : ℝ) (hb : b ≠ 0)
    (n : ℕ) (hg : AnalyticAt ℂ g r) (hg₀ : g r ≠ 0)
    (hf : F =ᶠ[𝓝 r] fun z => (z-r)^(n+1) * g z) :
    AnalyticAt ℂ (unitFactor a b n r g) r ∧
    unitFactor a b n r g r ≠ 0 ∧
    pencil a b F =ᶠ[𝓝 r] fun z => (z-r)^n * unitFactor a b n r g z := by
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  have hj : AnalyticAt ℂ (jet n r g) r := (hc.mul hg).add (ht.mul hg.deriv)
  have ha : AnalyticAt ℂ (fun _ : ℂ => (a : ℂ)) r := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ : ℂ => Complex.I * (b : ℂ)) r := analyticAt_const
  have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine ⟨((ha.mul ht).mul hg).sub (hi.mul hj), ?_, ?_⟩
  · simp [unitFactor, jet, Complex.I_ne_zero, hb', hn, hg₀]
  · filter_upwards [hf, derivative_germ n hg hf] with z hz hd
    simp only [pencil, hz, hd, unitFactor, pow_succ]
    ring

theorem pencil_order {F : ℂ → ℂ} {r : ℂ} (a b : ℝ) (hb : b ≠ 0)
    (n : ℕ) (hF : AnalyticAt ℂ F r)
    (hm : analyticOrderAt F r = ((n+1 : ℕ) : ℕ∞)) :
    analyticOrderAt (pencil a b F) r = (n : ℕ∞) := by
  obtain ⟨g, hg, hg₀, hf⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hf
  obtain ⟨hH, hH₀, he⟩ := one_root_factor a b hb n hg hg₀ hf
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hE := (((ht.pow n).mul hH).congr he.symm)
  exact hE.analyticOrderAt_eq_natCast.mpr
    ⟨unitFactor a b n r g, hH, hH₀, by simpa only [smul_eq_mul] using he⟩

end
end BoundaryPencil
```
