import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end

-- library carried over from zeta-v3-r1

-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

-- from e02/library/l00
theorem singleton_zero_of_reflection (Z : Multiset ℂ) (hone : Z.card = 1)
    (hreflect : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    ∃ ρ : ℂ, Z = {ρ} ∧ ρ.re = 1 / 2 ∧ Z.count ρ = 1 := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, Z = {ρ} := Multiset.card_eq_one.mp hone
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
    simpa using hreflect ρ (by simp)
  have hre := congrArg Complex.re hfix
  simp at hre
  exact ⟨ρ, rfl, by linarith, by simp⟩

-- from e02/library/l01
theorem certified_family_le_simpleCriticalZeroCount {T : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (D : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hone : ∀ i, (Z i).card = 1)
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change k ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hw (i : Fin k) : ∃ ρ ∈ D i, ρ ∈ S := by
    obtain ⟨ρ, heq⟩ := Multiset.card_eq_one.mp (hone i)
    have hm : ρ ∈ Z i := by simp [heq]
    have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
      simpa [heq] using hreflect i ρ hm
    have hre := congrArg Complex.re hfix
    simp at hre
    obtain ⟨hd, hz, hord⟩ := hlisted i ρ hm
    exact ⟨ρ, hd, hz.1, by linarith, hz.2.1, hz.2.2, by simpa [heq] using hord⟩
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS

-- from e04/library/l00
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

-- from e06/library/l00
theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]

-- from e07/library/l00
noncomputable section

namespace ContourMoment

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {s c : ℕ}

def residueForm (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ)) (x : V) : ℝ :=
  (∑ i, (A x i) ^ 2) + 2 * ((∑ j, (B x j) ^ 2) - ∑ j, (I x j) ^ 2)

theorem positive_dimension_le (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x) :
    Module.finrank ℝ V ≤ s + c := by
  let L := A.prod B
  have hinj : Function.Injective L := by
    intro x y heq
    by_contra hne
    have hz : L (x - y) = 0 := by rw [map_sub, heq, sub_self]
    have ha : A (x - y) = 0 := congrArg Prod.fst hz
    have hb : B (x - y) = 0 := congrArg Prod.snd hz
    have hn : 0 ≤ ∑ j, (I (x - y) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp := hpos (x - y) (sub_ne_zero.mpr hne)
    simp [residueForm, ha, hb] at hp
    simp only [map_sub, Pi.sub_apply] at hn
    linarith
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem simple_count_bound (A : V →ₗ[ℝ] (Fin s → ℝ))
    (B I : V →ₗ[ℝ] (Fin c → ℝ))
    (hpos : ∀ x : V, x ≠ 0 → 0 < residueForm A B I x)
    {N M : ℕ} (hcount : s + 2 * c + M ≤ N) :
    2 * Module.finrank ℝ V + M ≤ N + s := by
  have hd := positive_dimension_le A B I hpos
  omega

theorem density_of_positive_dimensions (d : ℝ → ℕ) (δ : ℝ)
    (hcount : ∀ᶠ T in Filter.atTop,
      2 * d T ≤ zeroCount T + simpleCriticalZeroCount T)
    (hdim : ∀ η > 0, ∀ᶠ T in Filter.atTop,
      (1 / 2 + δ - η) * (zeroCount T : ℝ) ≤ d T) :
    SimpleCriticalLowerDensityAtLeast (2 * δ) := by
  intro ε hε
  filter_upwards [hcount, hdim (ε / 2) (half_pos hε)] with T hc hd
  have hc' : 2 * (d T : ℝ) ≤ (zeroCount T : ℝ) + (simpleCriticalZeroCount T : ℝ) := by
    exact_mod_cast hc
  linarith only [hc', hd]

end ContourMoment

end

-- from e07/library/l01
namespace ContourLocal

open Filter Topology

theorem scaled_integrand_eq (m : ℕ) (u : ℂ) {r z b : ℂ} {g : ℂ → ℂ}
    (hg : HasDerivAt g b z) (hz : z ≠ r) :
    (z - r) * (u ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
      ((z - r) ^ (m + 1) * g z)) =
    (z - r) ^ (2 * m) * u ^ 2 * (((m : ℂ) + 1) * g z + (z - r) * b) ^ 3 / g z := by
  have ht : HasDerivAt (fun w : ℂ => w - r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  have hd : deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z =
      (z - r) ^ m * (((m : ℂ) + 1) * g z + (z - r) * b) := by
    calc
      _ = _ := ((ht.pow (m + 1)).mul hg).deriv
      _ = _ := by simp [pow_succ] <;> ring
  rw [hd, two_mul, pow_add (z - r) m m, pow_succ (z - r) m]
  by_cases hu : g z = 0
  · simp [hu]
  · have ht0 := sub_ne_zero.mpr hz
    have hm0 := pow_ne_zero m ht0
    field_simp [hu, ht0, hm0] <;> ring

theorem analytic_scaled_germ (m : ℕ) (r : ℂ) {p g : ℂ → ℂ}
    (hp : AnalyticAt ℂ p r) (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H r ∧
      H r = (if m = 0 then (p r * g r) ^ 2 else 0) ∧
      ∀ᶠ z in 𝓝[≠] r,
        (z - r) * (p z ^ 2 * (deriv (fun w : ℂ => (w - r) ^ (m + 1) * g w) z) ^ 3 /
          ((z - r) ^ (m + 1) * g z)) = H z := by
  let H := fun z : ℂ => (z - r) ^ (2 * m) * p z ^ 2 *
    (((m : ℂ) + 1) * g z + (z - r) * deriv g z) ^ 3 / g z
  refine ⟨H, ?_, ?_, ?_⟩
  · have ht : AnalyticAt ℂ (fun z : ℂ => z - r) r := by
      first | exact analyticAt_id.sub analyticAt_const | fun_prop
    have hc : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ) + 1) r := analyticAt_const
    have hb : AnalyticAt ℂ (fun z => ((m : ℂ) + 1) * g z + (z - r) * deriv g z) r :=
      (hc.mul hg).add (ht.mul hg.deriv)
    exact ((((ht.pow (2 * m)).mul (hp.pow 2)).mul (hb.pow 3)).div hg hu)
  · by_cases hm : m = 0
    · subst m
      simp [H] <;> field_simp [hu] <;> ring
    · have h2 : 2 * m ≠ 0 := by omega
      simp [H, hm, h2]
  · have ha : ∀ᶠ z in 𝓝 r, AnalyticAt ℂ g z := by
      first
      | exact hg.eventually_analyticAt
      | exact isOpen_analyticAt.mem_nhds hg
      | exact isOpen_setOf_analyticAt.mem_nhds hg
    have hz : ∀ᶠ z in 𝓝[≠] r, z ≠ r := self_mem_nhdsWithin
    filter_upwards [hz, ha.filter_mono nhdsWithin_le_nhds] with z hzr hzg
    exact scaled_integrand_eq m (p z) hzg.differentiableAt.hasDerivAt hzr

end ContourLocal

open Complex Filter Set Topology in
theorem hardy_simple_root_iff
    {H a : ℝ → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H t) (ha : ContinuousAt a t) (ha₀ : a t ≠ 0)
    (hmod : ∀ᶠ x in 𝓝 t, |H x| = a x * ‖riemannZeta ⟨1 / 2, x⟩‖) :
    (H t = 0 ∧ deriv H t ≠ 0) ↔
      (IsNontrivialZero ⟨1 / 2, t⟩ ∧
        analyticOrderAt riemannZeta ⟨1 / 2, t⟩ = 1) := by
  let L (x : ℝ) : ℂ := ⟨1 / 2, x⟩
  change ∀ᶠ x in 𝓝 t, |H x| = a x * ‖riemannZeta (L x)‖ at hmod
  change _ ↔ IsNontrivialZero (L t) ∧ analyticOrderAt riemannZeta (L t) = 1
  have hL : ContinuousAt L t := by
    first
    | dsimp only [L]; fun_prop
    | have he : L = fun x : ℝ => ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I := by
        funext x
        apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
      rw [he]
      fun_prop
  have hne : L t ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [L] at he
  have hζ : AnalyticAt ℂ riemannZeta (L t) := by
    first
    | exact analyticAt_riemannZeta hne
    | have hs : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      have hm : L t ∈ ({1}ᶜ : Set ℂ) := by simpa using hne
      have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
        intro z hz
        exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
      first
      | exact hd.analyticAt (hs.mem_nhds hm)
      | exact hd.analyticOnNhd hs _ hm
    | exact?
  have hzero : H t = 0 ↔ riemannZeta (L t) = 0 := by
    have he := hmod.self_of_nhds
    constructor
    · intro h
      have hp : a t * ‖riemannZeta (L t)‖ = 0 := by simpa [h] using he.symm
      exact norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha₀)
    · intro h
      exact abs_eq_zero.mp (by simpa [h] using he)
  by_cases h₀ : H t = 0
  case neg =>
    exact iff_of_false (fun h => h₀ h.1) (fun h => h₀ (hzero.mpr h.1.1))
  have hz := hzero.mp h₀
  have hn : IsNontrivialZero (L t) := ⟨hz, by norm_num [L], by norm_num [L]⟩
  suffices hs : deriv H t ≠ 0 ↔ analyticOrderAt riemannZeta (L t) = 1 from
    ⟨fun h => ⟨hn, hs.mp h.2⟩, fun h => ⟨h₀, hs.mpr h.2⟩⟩
  cases ho : analyticOrderAt riemannZeta (L t) using ENat.recTopCoe with
  | top =>
    have hv : ∀ᶠ z in 𝓝 (L t), riemannZeta z = 0 := by
      first
      | exact analyticOrderAt_eq_top.mp ho
      | exact hζ.analyticOrderAt_eq_top.mp ho
      | exact (analyticOrderAt_eq_top hζ).mp ho
      | exact?
    have hloc : H =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmod, hL.tendsto.eventually hv] with x hx hzx
      exact abs_eq_zero.mp (by simpa [hzx] using hx)
    have hd : deriv H t = 0 := by simpa using hloc.deriv_eq
    simp [hd]
  | coe n =>
    obtain ⟨g, hg, hg₀, hfac⟩ :
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g (L t) ∧ g (L t) ≠ 0 ∧
          ∀ᶠ z in 𝓝 (L t), riemannZeta z = (z - L t) ^ n • g z := by
      first
      | exact hζ.analyticOrderAt_eq_natCast.mp ho
      | exact (hζ.analyticOrderAt_eq_natCast n).mp ho
      | exact (analyticOrderAt_eq_natCast hζ).mp ho
      | exact?
    cases n with
    | zero =>
      have he := hfac.self_of_nhds
      exact (hg₀ (by simpa [hz] using he.symm)).elim
    | succ k =>
      have hdlim : Tendsto (fun x => ‖slope H t x‖) (𝓝[≠] t) (𝓝 ‖deriv H t‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hH.hasDerivAt).norm
      have hgL : ContinuousAt (fun x => g (L x)) t := hg.continuousAt.comp hL
      have hc : ContinuousAt
          (fun x : ℝ => |x - t| ^ k * (a x * ‖g (L x)‖)) t :=
        (show ContinuousAt (fun x : ℝ => |x - t| ^ k) t by fun_prop).mul
          (ha.mul hgL.norm)
      have hslope : (fun x => ‖slope H t x‖) =ᶠ[𝓝[≠] t]
          (fun x => |x - t| ^ k * (a x * ‖g (L x)‖)) := by
        have hxt : ∀ᶠ x in 𝓝[≠] t, x ≠ t := self_mem_nhdsWithin
        filter_upwards [hmod.filter_mono nhdsWithin_le_nhds,
          (hL.tendsto.eventually hfac).filter_mono nhdsWithin_le_nhds, hxt]
          with x hx hxg hnx
        have hdiff : L x - L t = ((x - t : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
        have hnorm : ‖L x - L t‖ = |x - t| := by
          rw [hdiff, norm_mul]
          generalize x - t = u
          simp [Real.norm_eq_abs]
        have hval : |H x| = |x - t| ^ (k + 1) * (a x * ‖g (L x)‖) := by
          rw [hx, hxg, norm_smul, norm_pow, hnorm]
          ring
        have hden : |x - t| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hnx)).ne'
        change ‖slope H t x‖ = |x - t| ^ k * (a x * ‖g (L x)‖)
        rw [slope_def_field, h₀, sub_zero, Real.norm_eq_abs, abs_div, hval, pow_succ]
        field_simp [hden] <;> ring
      have he : ‖deriv H t‖ = |t - t| ^ k * (a t * ‖g (L t)‖) :=
        tendsto_nhds_unique (hdlim.congr' hslope) (hc.tendsto.mono_left nhdsWithin_le_nhds)
      cases k with
      | zero =>
        have hd : deriv H t ≠ 0 := by
          intro h
          have hp : a t * ‖g (L t)‖ = 0 := by simpa [h] using he.symm
          exact hg₀ (norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha₀))
        exact iff_of_true hd (by simp)
      | succ j =>
        have hd : deriv H t = 0 := norm_eq_zero.mp (by simpa using he)
        apply iff_of_false (fun h => h hd)
        change (↑(j.succ.succ) : ℕ∞) ≠ ↑(1 : ℕ)
        exact_mod_cast (show j.succ.succ ≠ 1 by omega)



end Problem
