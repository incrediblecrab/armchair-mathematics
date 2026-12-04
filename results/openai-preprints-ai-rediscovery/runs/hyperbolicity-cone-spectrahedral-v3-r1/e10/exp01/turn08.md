```lean
namespace FibreSum

open Set Filter
open scoped Topology

noncomputable section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

private theorem cwArg_mul (c : ℝ) :
    Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
  simpa only [mul_zero] using h.tendsto 0

def cwDir (S : Set E) (hc : Convex ℝ S) (x : E) (hx : x ∈ S) : Submodule ℝ E where
  carrier := {v | ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S}
  zero_mem' := Eventually.of_forall (fun t => by simpa using hx)
  add_mem' := by
    intro u v hu hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ S at hu
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (u+v) ∈ S
    filter_upwards [(cwArg_mul 2).eventually hu, (cwArg_mul 2).eventually hv] with t h₁ h₂
    have hh := hc h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) + 1/2 = 1)
    have he : (1/2:ℝ) • (x + (2*t) • u) + (1/2:ℝ) • (x + (2*t) • v) =
        x + t • (u+v) := by module
    exact he ▸ hh
  smul_mem' := by
    intro c v hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (c • v) ∈ S
    filter_upwards [(cwArg_mul c).eventually hv] with t ht
    simpa only [smul_smul, mul_comm t c] using ht

theorem cwDir_le_mix (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    cwDir S hc y hy ≤ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb hab) := by
  intro v hv
  change ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ S at hv
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • v ∈ S
  filter_upwards [(cwArg_mul a⁻¹).eventually hv] with t ht
  have hh := hc ht hz ha.le hb hab
  have he : a • (y + (a⁻¹*t) • v) + b • z = (a • y + b • z) + t • v := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    abel
  exact he ▸ hh

theorem cwDir_chord (S : Set E) (hc : Convex ℝ S) {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    y-z ∈ cwDir S hc (a • y + b • z) (hc hy hz ha.le hb.le hab) := by
  change ∀ᶠ t : ℝ in 𝓝 0, (a • y + b • z) + t • (y-z) ∈ S
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) hb] with t ht
  have hh := hc hy hz (by linarith [ht.1] : 0 ≤ a+t) (by linarith [ht.2] : 0 ≤ b-t)
    (by linarith : (a+t)+(b-t)=1)
  have he : (a+t) • y + (b-t) • z = (a • y + b • z) + t • (y-z) := by module
  exact he ▸ hh

theorem cwDir_no_right (S : Set E) (hc : Convex ℝ S) {x v : E} (hx : x ∈ S)
    (hstop : ∀ t : ℝ, 0 < t → x+t • v ∉ S) : v ∉ cwDir S hc x hx := by
  intro h
  change ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ S at h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hm⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact hstop t ht hm

example (S : Set E) (x : E) (h : x ∈ S.extremePoints ℝ) : True := by
  obtain ⟨hx, h₁⟩ := h
  trace_state
  trivial

example {S : Set E} {x y z : E} (h : x ∈ openSegment ℝ y z) : True := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := h
  trace_state
  trivial

end
end FibreSum
```
