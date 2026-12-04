```lean
namespace FibreSum

noncomputable section
open Set Filter
open scoped Topology

private theorem cwArg_mul (c : ℝ) :
    Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
  simpa only [mul_zero] using h.tendsto 0

def cwDir {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (hc : Convex ℝ S) (x : E) (hx : x ∈ S) : Submodule ℝ E where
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

section Directions
variable {E : Type} [AddCommGroup E] [Module ℝ E]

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

private theorem cwDir_lt_stop (S : Set E) (hc : Convex ℝ S)
    {x y z v : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : a • y + b • z = x) (hv : v ∈ cwDir S hc x hx)
    (hstop : ∀ t : ℝ, 0 < t → y+t • v ∉ S) :
    cwDir S hc y hy < cwDir S hc x hx := by
  subst x
  exact lt_of_le_not_ge (cwDir_le_mix S hc hy hz ha hb hab)
    (fun h => cwDir_no_right S hc hy hstop (h hv))

end Directions

theorem cwChord_endpoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {x v : E} (hx : x ∈ S) (hv0 : v ≠ 0)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S) :
    ∃ (p q : E) (a b : ℝ),
      p ∈ S ∧ q ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • q = x ∧
      (∀ t : ℝ, 0 < t → p + t • v ∉ S) ∧
      (∀ t : ℝ, 0 < t → q + t • (-v) ∉ S) := by
  let f : ℝ → E := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨m, _, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
  let L : ℝ := (‖m‖ + ‖x‖) / ‖v‖
  have hL (t : ℝ) (ht : f t ∈ S) : t ∈ Icc (-L) L := by
    apply abs_le.mp
    apply (le_div_iff₀ (norm_pos_iff.mpr hv0)).2
    calc
      |t| * ‖v‖ = ‖f t - x‖ := by simp [f, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖m‖ + ‖x‖ := add_le_add ((isMaxOn_iff.mp hm) _ ht) le_rfl
  let T : Set ℝ := Icc (-L) L ∩ f ⁻¹' S
  have hT : IsCompact T := isCompact_Icc.inter_right (hS.isClosed.preimage hf)
  have memT (t : ℝ) : t ∈ T ↔ f t ∈ S := ⟨fun h => h.2, fun h => ⟨hL t h, h⟩⟩
  have hn : T.Nonempty := ⟨0, (memT 0).2 (by simpa [f] using hx)⟩
  obtain ⟨l, hl, hmin⟩ := hT.exists_isMinOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨u, hu, hmax⟩ := hT.exists_isMaxOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have lo (t : ℝ) (ht : f t ∈ S) : l ≤ t := (isMinOn_iff.mp hmin) t ((memT t).2 ht)
  have hi (t : ℝ) (ht : f t ∈ S) : t ≤ u := (isMaxOn_iff.mp hmax) t ((memT t).2 ht)
  have hl0 : l < 0 := by
    have hh : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact (lo t hmem).trans_lt ht
  have hu0 : 0 < u := by
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.trans_le (hi t hmem)
  have hd : 0 < u-l := sub_pos.mpr (hl0.trans hu0)
  let a := -l / (u-l)
  let b := u / (u-l)
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  have hz : a*u+b*l=0 := by
    dsimp [a,b]
    field_simp [hd.ne'] <;> ring
  refine ⟨f u, f l, a, b, (memT u).1 hu, (memT l).1 hl,
    div_pos (neg_pos.mpr hl0) hd, div_pos hu0 hd, hab, ?_, ?_, ?_⟩
  · calc
      a • f u + b • f l = (a+b) • x + (a*u+b*l) • v := by
        simp only [f, smul_add, add_smul, smul_smul]
        abel
      _ = x := by rw [hab, hz, one_smul, zero_smul, add_zero]
  · intro t ht hbad
    have hmem : f (u+t) ∈ S := by simpa only [f, add_smul, add_assoc] using hbad
    linarith only [hi (u+t) hmem, ht]
  · intro t ht hbad
    have he : f (l-t) = f l + t • (-v) := by
      simp only [f, sub_smul, smul_neg, sub_eq_add_neg, add_assoc]
    linarith only [lo (l-t) (he ▸ hbad), ht]

theorem cwCompact_extreme_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hc : Convex ℝ S) :
    S ⊆ convexHull ℝ (S.extremePoints ℝ) := by
  classical
  have hall : ∀ (n : ℕ) (x : E) (hx : x ∈ S), Module.finrank ℝ (cwDir S hc x hx) = n →
      x ∈ convexHull ℝ (S.extremePoints ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hstep : ∃ v : E, v ∈ cwDir S hc x hx ∧ v ≠ 0
      · obtain ⟨v, hv, hv0⟩ := hstep
        obtain ⟨p,q,a,b,hp,hq,ha,hb,hab,he,hpr,hql⟩ := cwChord_endpoints hS hx hv0 hv
        have h₁ := cwDir_lt_stop S hc hx hp hq ha hb.le hab he hv hpr
        have h₂ := cwDir_lt_stop S hc hx hq hp hb ha.le (by linarith : b+a=1)
          ((add_comm _ _).trans he) ((cwDir S hc x hx).neg_mem hv) hql
        have dp : Module.finrank ℝ (cwDir S hc p hp) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₁
        have dq : Module.finrank ℝ (cwDir S hc q hq) < n := by
          rw [← hn]
          exact Submodule.finrank_lt_finrank_of_lt h₂
        exact he ▸ (convex_convexHull ℝ _) (ih _ dp p hp rfl) (ih _ dq q hq rfl)
          ha.le hb.le hab
      · apply subset_convexHull ℝ _
        refine ⟨hx, ?_⟩
        intro y hy z hz hseg
        obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
        have hdir : y-z ∈ cwDir S hc x hx := by
          subst x
          exact cwDir_chord S hc hy hz ha hb hab
        by_contra hne
        apply hstep
        refine ⟨y-z, hdir, ?_⟩
        intro h0
        have hyz := sub_eq_zero.mp h0
        rw [← hyz, ← add_smul, hab, one_smul] at he
        exact hne he
  exact fun x hx => hall _ x hx rfl

end
end FibreSum
```
