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

-- from e07/library/l02
open Set MeasureTheory
open scoped ENNReal

namespace PassingCenters

theorem increment_sq_le_energy {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (f b - f a)^2 ≤ (b-a) * ∫ x in a..b, (g x)^2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let c : ℝ := (f b - f a) / (b-a)
  have hc : c * (b-a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab'.ne')
  have hFTC : (∫ x in a..b, g x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hg.intervalIntegrable _ _)
  have h₁ : Continuous (fun x => (g x)^2 - (2*c) * g x) := by fun_prop
  have h₂ : Continuous (fun x => (2*c) * g x) := by fun_prop
  have h₃ : Continuous (fun x => (g x)^2) := by fun_prop
  have hQ : 0 ≤ (∫ x in a..b, (g x)^2) - (2*c)*(f b-f a) + (b-a)*c^2 := by
    calc
      0 ≤ ∫ x in a..b, (g x-c)^2 :=
        intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
      _ = ∫ x in a..b, ((g x)^2 - (2*c)*g x) + c^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_sub (h₃.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const, smul_eq_mul]
  rw [← hc] at hQ ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hQ]

theorem two_tests {F D A : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, HasDerivAt D (A x) x)
    (hA : Continuous A) (hsmall : 2 * |F t| ≤ h * |D t|)
    (hcurv : 4*h*(∫ v in t-h..t+h, (A v)^2) < (D t)^2) :
    ∃ x ∈ Icc (t-h) (t+h), F x = 0 ∧ D x ≠ 0 := by
  let E := ∫ v in t-h..t+h, (A v)^2
  change 4*h*E < (D t)^2 at hcurv
  have hA₂ : Continuous (fun v => (A v)^2) := by fun_prop
  have hseg (a b : ℝ) (ha : t-h ≤ a) (hab : a ≤ b) (hb : b ≤ t+h)
      (hlen : b-a ≤ h) : (D b-D a)^2 ≤ h*E := by
    have hmono : (∫ v in a..b, (A v)^2) ≤ E :=
      intervalIntegral.integral_mono_interval ha hab hb
        (Filter.Eventually.of_forall (fun v => sq_nonneg (A v))) (hA₂.intervalIntegrable _ _)
    exact (increment_sq_le_energy hab hD hA).trans
      (mul_le_mul hlen hmono (intervalIntegral.integral_nonneg hab (fun v _ => sq_nonneg _)) hh.le)
  have hnear (x : ℝ) (hx : x ∈ Icc (t-h) (t+h)) : |D x-D t| < |D t|/2 := by
    have hs : (D x-D t)^2 ≤ h*E := by
      rcases le_total t x with htx | hxt
      · exact hseg t x (by linarith) htx hx.2 (by linarith [hx.2])
      · nlinarith only [hseg x t hx.1 hxt (by linarith) (by linarith [hx.1])]
    by_contra! hle
    have hp := mul_self_le_mul_self (by positivity : 0 ≤ |D t|/2) hle
    nlinarith only [hp, sq_abs (D x-D t), sq_abs (D t), hs, hcurv]
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  obtain ⟨a, ha, hea⟩ := exists_hasDerivAt_eq_slope F D (show t-h < t by linarith)
    hcont.continuousOn (fun x _ => hF x)
  obtain ⟨b, hb, heb⟩ := exists_hasDerivAt_eq_slope F D (show t < t+h by linarith)
    hcont.continuousOn (fun x _ => hF x)
  rw [show t-(t-h) = h by ring] at hea
  rw [show t+h-t = h by ring] at heb
  have hleft := (eq_div_iff hh.ne').mp hea
  have hright := (eq_div_iff hh.ne').mp heb
  have hda := abs_lt.mp (hnear a ⟨ha.1.le, by linarith [ha.2]⟩)
  have hdb := abs_lt.mp (hnear b ⟨by linarith [hb.1], hb.2.le⟩)
  have hfval := abs_le.mp (show |F t| ≤ h*|D t|/2 by linarith)
  have hroot : (0 : ℝ) ∈ F '' Icc (t-h) (t+h) := by
    rcases le_or_gt 0 (D t) with hp | hn
    · rw [abs_of_nonneg hp] at hda hdb hfval
      apply intermediate_value_Icc (by linarith) hcont.continuousOn
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_right hda.1 hh, hleft, hfval.2],
        by nlinarith only [mul_lt_mul_of_pos_right hdb.1 hh, hright, hfval.1]⟩
    · rw [abs_of_neg hn] at hda hdb hfval
      apply intermediate_value_Icc' (by linarith) hcont.continuousOn
      exact ⟨by nlinarith only [mul_lt_mul_of_pos_right hdb.2 hh, hright, hfval.2],
        by nlinarith only [mul_lt_mul_of_pos_right hda.2 hh, hleft, hfval.1]⟩
  obtain ⟨x, hx, hx0⟩ := hroot
  refine ⟨x, hx, hx0, ?_⟩
  intro hd0
  have hp := hnear x hx
  rw [hd0, zero_sub, abs_neg] at hp
  linarith [abs_nonneg (D t)]

end PassingCenters

-- from e07/library/l03
open Set MeasureTheory
open scoped ENNReal

namespace PassingCenters

theorem volume_le_of_root_cover {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {G : Set ℝ} {h : ℝ}
    (hcover : ∀ t ∈ G, ∃ i ∈ s, c i ∈ Icc (t-h) (t+h)) :
    volume G ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  have hlen (u : ℝ) : u+h-(u-h) = 2*h := by ring
  calc
    volume G ≤ volume (⋃ i ∈ s, Icc (c i-h) (c i+h)) := by
      apply measure_mono
      intro t ht
      obtain ⟨i, hi, h₁, h₂⟩ := hcover t ht
      exact mem_iUnion₂.mpr ⟨i, hi, by constructor <;> linarith⟩
    _ ≤ ∑ i ∈ s, volume (Icc (c i-h) (c i+h)) :=
      measure_biUnion_finset_le s fun i => Icc (c i-h) (c i+h)
    _ = _ := by simp [Real.volume_Icc, hlen, nsmul_eq_mul]

theorem volume_le_simpleCriticalZeroCount {T h : ℝ} {G : Set ℝ}
    (hN : 0 < zeroCount T)
    (hcert : ∀ t ∈ G, ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1 ∧
      ρ.im ∈ Icc (t-h) (t+h)) :
    volume G ≤ (simpleCriticalZeroCount T : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change volume G ≤ (S.ncard : ℝ≥0∞) * ENNReal.ofReal (2*h)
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
  rw [ncard_eq_toFinset_card S hS]
  apply volume_le_of_root_cover hS.toFinset Complex.im
  intro t ht
  obtain ⟨ρ, hz, hre, hp, hT, ho, hw⟩ := hcert t ht
  exact ⟨ρ, hS.mem_toFinset.mpr ⟨hz, hre, hp, hT, ho⟩, hw⟩

theorem density_of_passing_measure {p C : ℝ} (hp : 0 ≤ p) (hC : 0 < C)
    (G : ℝ → Set ℝ)
    (hcert : ∀ᶠ T in Filter.atTop, 0 < zeroCount T → ∀ t ∈ G T,
      ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderAt riemannZeta ρ = 1 ∧
        ρ.im ∈ Icc (t - 1 / Real.log T) (t + 1 / Real.log T))
    (hgood : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (p*T) ≤ volume (G T))
    (hden : ∀ᶠ T in Filter.atTop, (zeroCount T : ℝ) ≤ C*T*Real.log T) :
    SimpleCriticalLowerDensityAtLeast (p/(2*C)) := by
  intro ε hε
  filter_upwards [hcert, hgood, hden, Filter.eventually_ge_atTop (2 : ℝ)] with T hc hg hd hT
  by_cases hN : 0 < zeroCount T
  · have hl : 0 < Real.log T := Real.log_pos (by linarith)
    have hv := hg.trans (volume_le_simpleCriticalZeroCount (h := 1 / Real.log T) hN (hc hN))
    have hlen : 0 ≤ 2*(1/Real.log T) := by positivity
    have hS : 0 ≤ (simpleCriticalZeroCount T : ℝ) := Nat.cast_nonneg _
    have hm : p*T ≤ (simpleCriticalZeroCount T : ℝ) * (2*(1/Real.log T)) := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS hlen)).mp
      rw [ENNReal.ofReal_mul hS]
      simpa using hv
    have hm' : p*T*Real.log T ≤ 2*(simpleCriticalZeroCount T : ℝ) := by
      calc
        _ ≤ ((simpleCriticalZeroCount T : ℝ)*(2*(1/Real.log T))) * Real.log T :=
          mul_le_mul_of_nonneg_right hm hl.le
        _ = _ := by field_simp [hl.ne'] <;> ring
    calc
      _ ≤ (p/(2*C)) * (zeroCount T : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (p*(zeroCount T : ℝ))/(2*C) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hd hp, mul_le_mul_of_nonneg_left hm' hC.le])
  · have hz : zeroCount T = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

end PassingCenters

open ArithmeticFunction in
set_option maxHeartbeats 2500000 in
theorem selberg_exact_gcd_diagonal_minimum (M : ℕ) (hM : 1 ≤ M) :
    IsLeast
      {q : ℝ | ∃ v : ℕ → ℝ, v 1 = 1 ∧
        q = ∑ h ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          (Nat.gcd h k : ℝ) * v h * v k}
      (1 / ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, (1 : ℝ) / r.totient) := by
  classical
  let D := Finset.Icc 1 M
  let W := ∑ r ∈ D.filter Squarefree, (1 : ℝ) / r.totient
  let u (r : ℕ) : ℝ := (moebius r : ℤ)
  let L (n : ℕ) (v : ℕ → ℝ) (r : ℕ) : ℝ :=
    ∑ d ∈ Finset.Icc 1 n, if r ∣ d then v d else 0
  have hone : 1 ∈ D := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hW : 0 < W := by
    apply Finset.sum_pos' (fun i _ => by positivity)
    exact ⟨1, Finset.mem_filter.mpr ⟨hone, by simp⟩, by norm_num⟩
  have hmu (n : ℕ) : (∑ d ∈ n.divisors, u d) = if n = 1 then 1 else 0 := by
    have hi : (∑ d ∈ n.divisors, moebius d) = (if n = 1 then 1 else 0 : ℤ) := by
      first
      | exact sum_moebius_eq n
      | simpa only [one_apply] using sum_moebius_eq n
      | rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
      | rw [← mul_coe_zeta_apply, moebius_mul_coe_zeta, one_apply]
      | exact?
    dsimp only [u]
    by_cases e : n = 1 <;> simp only [e, if_true, if_false] at hi ⊢ <;> exact_mod_cast hi
  have hmu2 (n : ℕ) : u n ^ 2 = if Squarefree n then 1 else 0 := by
    have hs (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    dsimp only [u]
    by_cases h : Squarefree n
    · rw [if_pos h]
      have hi : moebius n ^ 2 = 1 := by
        first
        | rw [moebius_apply_of_squarefree h]; exact hs _
        | simpa [moebius, h] using hs n.primeFactors.card
        | simp [moebius, h, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
      exact_mod_cast hi
    · rw [if_neg h]
      have hi : moebius n = 0 := by
        first | exact moebius_eq_zero_of_not_squarefree h | simp [moebius, h]
      simp [hi]
  have mass : (∑ r ∈ D, u r ^ 2 / (r.totient : ℝ)) = W := by
    unfold W
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : Squarefree r <;> simp [hmu2, h]
  have restrict_sum (n : ℕ) (hn : n ∈ D) (f : ℕ → ℝ) :
      (∑ r ∈ D, if r ∣ n then f r else 0) = ∑ r ∈ n.divisors, f r := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    rw [← Finset.sum_filter]
    have he : D.filter (· ∣ n) = n.divisors := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd⟩
        exact ⟨hd, Nat.ne_of_gt hl⟩
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hl, (Nat.le_of_dvd hl hd).trans hh⟩, hd⟩
    rw [he]
  have switch (v f : ℕ → ℝ) :
      (∑ r ∈ D, f r * L M v r) =
        ∑ h ∈ D, v h * ∑ r ∈ D, if r ∣ h then f r else 0 := by
    simp only [D, L, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hd : r ∣ h <;> simp [hd, mul_comm]
  have dual (v : ℕ → ℝ) : (∑ r ∈ D, u r * L M v r) = v 1 := by
    rw [switch]
    calc
      _ = ∑ h ∈ D, if h = 1 then v 1 else 0 := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [restrict_sum h hh, hmu]
        by_cases e : h = 1 <;> simp [e]
      _ = _ := by simp [hone]
  have kernel {h k : ℕ} (hh : h ∈ D) (hk : k ∈ D) :
      (Nat.gcd h k : ℝ) =
        ∑ r ∈ D, if r ∣ h ∧ r ∣ k then (r.totient : ℝ) else 0 := by
    obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hh
    have hg : Nat.gcd h k ∈ D := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ hp, (Nat.le_of_dvd hp (Nat.gcd_dvd_left h k)).trans hle⟩
    calc
      _ = ∑ r ∈ (Nat.gcd h k).divisors, (r.totient : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd h k)).symm
      _ = ∑ r ∈ D, if r ∣ Nat.gcd h k then (r.totient : ℝ) else 0 :=
        (restrict_sum _ hg _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        have e : r ∣ Nat.gcd h k ↔ r ∣ h ∧ r ∣ k :=
          ⟨fun hd => ⟨hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩,
            fun hd => Nat.dvd_gcd hd.1 hd.2⟩
        simp only [e]
  have gram (v : ℕ → ℝ) :
      (∑ h ∈ D, ∑ k ∈ D, (Nat.gcd h k : ℝ) * v h * v k) =
        ∑ r ∈ D, (r.totient : ℝ) * (L M v r) ^ 2 := by
    symm
    calc
      _ = ∑ r ∈ D, ((r.totient : ℝ) * L M v r) * L M v r := by
        simp only [sq, mul_assoc]
      _ = _ := switch v (fun r => (r.totient : ℝ) * L M v r)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h hh
        have row :
            (∑ r ∈ D, if r ∣ h then (r.totient : ℝ) * L M v r else 0) =
              ∑ k ∈ D, v k * (Nat.gcd h k : ℝ) := by
          calc
            _ = ∑ r ∈ D, (if r ∣ h then (r.totient : ℝ) else 0) * L M v r := by
              simp only [ite_mul, zero_mul]
            _ = _ := switch v (fun r => if r ∣ h then (r.totient : ℝ) else 0)
            _ = _ := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [kernel hh hk]
              apply congrArg (v k * ·)
              apply Finset.sum_congr rfl
              intro r _
              by_cases a : r ∣ h <;> by_cases b : r ∣ k <;> simp [a, b]
        rw [row, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  have onto (n : ℕ) : ∀ y : ℕ → ℝ, ∃ v : ℕ → ℝ,
      ∀ r ∈ Finset.Icc 1 n, L n v r = y r := by
    induction n with
    | zero => exact fun _ => ⟨fun _ => 0, by simp⟩
    | succ n ih =>
      intro y
      obtain ⟨v, hv⟩ := ih (fun r => y r - if r ∣ n+1 then y (n+1) else 0)
      let w (d : ℕ) := if d = n+1 then y (n+1) else v d
      have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      refine ⟨w, ?_⟩
      intro r hr
      have hold : (∑ d ∈ Finset.Icc 1 n, if r ∣ d then w d else 0) = L n v r := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : d ≠ n+1 := by have := (Finset.mem_Icc.mp hd).2; omega
        simp [w, hne]
      have hw : w (n+1) = y (n+1) := by simp [w]
      rw [L, he, Finset.sum_insert (by simp), hold, hw]
      obtain ⟨hrp, hrl⟩ := Finset.mem_Icc.mp hr
      by_cases e : r = n+1
      · subst r
        have hz : L n v (n+1) = 0 := by
          apply Finset.sum_eq_zero
          intro d hd
          obtain ⟨hdp, hdl⟩ := Finset.mem_Icc.mp hd
          exact if_neg fun hdvd => by have := Nat.le_of_dvd hdp hdvd; omega
        simp [hz]
      · rw [hv r (Finset.mem_Icc.mpr ⟨hrp, by omega⟩)]
        ring
  let y (r : ℕ) : ℝ := u r / r.totient / W
  have hy : (∑ r ∈ D, u r * y r) = 1 := by
    calc
      _ = (∑ r ∈ D, u r ^ 2 / (r.totient : ℝ)) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ => by dsimp only [y]; ring
      _ = 1 := by rw [mass, div_self hW.ne']
  have hyφ {r : ℕ} (hr : r ∈ D) : (r.totient : ℝ) * y r = u r / W := by
    have hp := (Finset.mem_Icc.mp hr).1
    have hφ : 0 < r.totient := by
      first | exact Nat.totient_pos.mpr hp | exact Nat.totient_pos hp | exact?
    have hφ' : (r.totient : ℝ) ≠ 0 := by exact_mod_cast hφ.ne'
    dsimp only [y]
    field_simp
  have yy : (∑ r ∈ D, (r.totient : ℝ) * y r ^ 2) = 1 / W := by
    calc
      _ = (∑ r ∈ D, u r * y r) / W := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        rw [sq, ← mul_assoc, hyφ hr]
        ring
      _ = _ := by rw [hy]
  have cross (v : ℕ → ℝ) :
      (∑ r ∈ D, ((r.totient : ℝ) * y r) * L M v r) = v 1 / W := by
    rw [← dual v, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hyφ hr]
    ring
  change IsLeast {q : ℝ | ∃ v : ℕ → ℝ, v 1 = 1 ∧
    q = ∑ h ∈ D, ∑ k ∈ D, (Nat.gcd h k : ℝ) * v h * v k} (1 / W)
  constructor
  · obtain ⟨v, hv⟩ := onto M y
    have hv1 : v 1 = 1 := by
      rw [← dual v, ← hy]
      exact Finset.sum_congr rfl fun r hr => by rw [hv r hr]
    refine ⟨v, hv1, ?_⟩
    rw [gram, ← yy]
    exact Finset.sum_congr rfl fun r hr => by rw [hv r hr]
  · rintro q ⟨v, hv, rfl⟩
    rw [gram]
    calc
      1 / W = 2 * (∑ r ∈ D, ((r.totient : ℝ) * y r) * L M v r) -
          ∑ r ∈ D, (r.totient : ℝ) * y r ^ 2 := by rw [cross, hv, yy]; ring
      _ ≤ _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro r hr
        nlinarith only [mul_nonneg (Nat.cast_nonneg (R := ℝ) r.totient)
          (sq_nonneg (L M v r - y r))]



end Problem
