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
set_option maxHeartbeats 3000000 in
theorem selberg_bounded_mollifier_coordinates (M : ℕ) (hM : 1 ≤ M) :
    let D := Finset.Icc 1 M
    let S := D.filter Squarefree
    let W := ∑ n ∈ S, (1 : ℝ) / n.totient
    let v := fun d : ℕ => ((moebius d : ℤ) : ℝ) *
      (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n.totient) / W
    v 1 = 1 ∧ (∀ d ∉ S, v d = 0) ∧ (∀ d, |(d : ℝ) * v d| ≤ 1) ∧
      ∀ r ∈ D, (∑ d ∈ D, if r ∣ d then v d else 0) =
        ((moebius r : ℤ) : ℝ) / r.totient / W := by
  classical
  let D := Finset.Icc 1 M
  let S := D.filter Squarefree
  let w (n : ℕ) : ℝ := 1 / n.totient
  let W := ∑ n ∈ S, w n
  let u (d : ℕ) : ℝ := (moebius d : ℤ)
  let R (d : ℕ) := S.filter (fun n => d ∣ n)
  let A (d : ℕ) := ∑ n ∈ R d, w n
  let v (d : ℕ) := u d * A d / W
  change v 1 = 1 ∧ (∀ d ∉ S, v d = 0) ∧ (∀ d, |(d : ℝ) * v d| ≤ 1) ∧
    ∀ r ∈ D, (∑ d ∈ D, if r ∣ d then v d else 0) = u r / r.totient / W
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : 0 < W := by
    apply Finset.sum_pos' (fun n _ => hw n)
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by simp⟩,
      by norm_num [w]⟩
  have down {n a : ℕ} (hn : n ∈ S) (ha : a ∣ n) : a ∈ S := by
    obtain ⟨hnD, hsf⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hnD
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos ha hl, (Nat.le_of_dvd hl ha).trans hh⟩, ?_⟩
    exact fun x hx => hsf x (hx.trans ha)
  have hA1 : A 1 = W := by simp [A, R, W]
  have outside (d : ℕ) (hd : d ∉ S) : v d = 0 := by
    have hz : A d = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨hs, hdn⟩ := Finset.mem_filter.mp hn
      exact (hd (down hs hdn)).elim
    simp [v, hz]
  -- Pair each multiple of p*d with the squarefree integer obtained by removing p.
  have thin (p d : ℕ) (hp : p.Prime) : (p : ℝ) * A (p*d) ≤ A d := by
    let B := (R d).filter (fun k => p*k ∈ S)
    have free {k : ℕ} (hk : k ∈ B) : ¬ p ∣ k := by
      obtain ⟨_, hs⟩ := Finset.mem_filter.mp hk
      have hsf := (Finset.mem_filter.mp hs).2
      intro hd
      have hunit : IsUnit p := hsf p (mul_dvd_mul (dvd_refl p) hd)
      exact hp.ne_one (by simpa using hunit)
    have image_eq : R (p*d) = B.image (fun k => p*k) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hs, j, hj⟩ := Finset.mem_filter.mp hn
        have he : n = p*(d*j) := hj.trans (Nat.mul_assoc p d j)
        rw [he] at hs
        refine Finset.mem_image.mpr ⟨d*j, Finset.mem_filter.mpr ⟨?_, hs⟩, he.symm⟩
        exact Finset.mem_filter.mpr
          ⟨down hs (dvd_mul_of_dvd_right (dvd_refl _) _), ⟨j, rfl⟩⟩
      · intro hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr
          ⟨hs, mul_dvd_mul (dvd_refl p) (Finset.mem_filter.mp hr).2⟩
    have hdj : Disjoint B (R (p*d)) := by
      apply Finset.disjoint_left.mpr
      intro k hk hn
      exact free hk ((dvd_mul_of_dvd_left (dvd_refl p) d).trans (Finset.mem_filter.mp hn).2)
    have weight (k : ℕ) (hk : k ∈ B) : w k = ((p : ℝ) - 1) * w (p*k) := by
      have hc := hp.coprime_iff_not_dvd.mpr (free hk)
      have ht : ((p*k).totient : ℝ) = ((p : ℝ) - 1) * (k.totient : ℝ) := by
        rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.pos,
          Nat.cast_one]
      have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
      have hkS : k ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      have hkpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
      have hkt : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hkpos).ne'
      dsimp only [w]
      rw [ht]
      field_simp [hp1, hkt] <;> ring
    have strip : (∑ k ∈ B, w k) = ((p : ℝ) - 1) * A (p*d) := by
      change _ = ((p : ℝ) - 1) * ∑ n ∈ R (p*d), w n
      rw [image_eq, Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e),
        Finset.mul_sum]
      exact Finset.sum_congr rfl weight
    calc
      (p : ℝ) * A (p*d) = (∑ k ∈ B, w k) + A (p*d) := by rw [strip]; ring
      _ = ∑ k ∈ B ∪ R (p*d), w k := (Finset.sum_union hdj).symm
      _ ≤ A d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rcases Finset.mem_union.mp hk with h | h
          · exact (Finset.mem_filter.mp h).1
          · obtain ⟨hs, hd⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hs, (dvd_mul_of_dvd_right (dvd_refl d) p).trans hd⟩
        · exact fun k _ _ => hw k
  have major (d : ℕ) : d ≠ 0 → (d : ℝ) * A d ≤ W := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases e : d = 1
      · simp [e, hA1]
      obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd e
      subst d
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hd (by simp [h]))
      have hlt : k < p*k := by simpa only [one_mul] using mul_lt_mul_of_pos_right hp.one_lt hkpos
      calc
        ((p*k : ℕ) : ℝ) * A (p*k) = (k : ℝ) * ((p : ℝ) * A (p*k)) := by push_cast; ring
        _ ≤ (k : ℝ) * A k := mul_le_mul_of_nonneg_left (thin p k hp) (Nat.cast_nonneg _)
        _ ≤ W := ih k hlt hkpos.ne'
  have mu_sum (n : ℕ) : (∑ d ∈ n.divisors, u d) = if n = 1 then 1 else 0 := by
    have hi : (∑ d ∈ n.divisors, moebius d) = (if n = 1 then 1 else 0 : ℤ) := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta] <;> rfl
    dsimp only [u]
    by_cases e : n = 1 <;> simp only [e, ite_true, ite_false] at hi ⊢ <;> exact_mod_cast hi
  have abs_u {d : ℕ} (hd : Squarefree d) : |u d| ≤ 1 := by
    have hs (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    have hi : moebius d ^ 2 = 1 := by
      rw [moebius_apply_of_squarefree hd]
      exact hs _
    have hr : u d ^ 2 = 1 := by dsimp only [u]; exact_mod_cast hi
    nlinarith only [hr, sq_abs (u d), sq_nonneg (|u d| - 1)]
  have inner (r n : ℕ) (hr : r ∈ D) (hn : n ∈ S) :
      (∑ d ∈ D, if r ∣ d ∧ d ∣ n then u d else 0) = if r = n then u r else 0 := by
    by_cases hd : r ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hrp := (Finset.mem_Icc.mp hr).1
      have hnp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hk0 : k ≠ 0 := fun e => by simp [e] at hnp
      have he : D.filter (fun d => r ∣ d ∧ d ∣ r*k) =
          k.divisors.image (fun j => r*j) := by
        ext d
        constructor
        · intro h
          obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Finset.mem_filter.mp h
          obtain ⟨i, hi⟩ := hj
          have hdj : j ∣ k := ⟨i, Nat.eq_of_mul_eq_mul_left hrp (hi.trans (Nat.mul_assoc r j i))⟩
          exact Finset.mem_image.mpr ⟨j, Nat.mem_divisors.mpr ⟨hdj, hk0⟩, rfl⟩
        · intro h
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          have hdj : r*j ∣ r*k := mul_dvd_mul (dvd_refl r) (Nat.mem_divisors.mp hj).1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (down hn hdj)).1, ⟨j, rfl⟩, hdj⟩
      have mult (j : ℕ) (hj : j ∈ k.divisors) : u (r*j) = u r * u j := by
        have hdj : r*j ∣ r*k := mul_dvd_mul (dvd_refl r) (Nat.mem_divisors.mp hj).1
        have hg : IsUnit (r.gcd j) := (Finset.mem_filter.mp hn).2 (r.gcd j)
          ((mul_dvd_mul (Nat.gcd_dvd_left r j) (Nat.gcd_dvd_right r j)).trans hdj)
        have hc : r.Coprime j := by change r.gcd j = 1; simpa using hg
        have hi : moebius (r*j) = moebius r * moebius j := by
          first | exact isMultiplicative_moebius.map_mul_of_coprime hc | exact?
        dsimp only [u]
        exact_mod_cast hi
      rw [← Finset.sum_filter, he,
        Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hrp e)]
      calc
        _ = u r * ∑ j ∈ k.divisors, u j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl mult
        _ = _ := by
          rw [mu_sum]
          by_cases hk : k = 1
          · simp [hk]
          · have hne : r ≠ r*k := by
              intro e
              exact hk (Nat.eq_of_mul_eq_mul_left hrp (show r*k = r*1 by simpa using e.symm))
            simp [hk, hne]
    · have hne : r ≠ n := by rintro rfl; exact hd (dvd_refl _)
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro d _
      exact if_neg (fun h => hd (h.1.trans h.2))
  refine ⟨?_, outside, ?_, ?_⟩
  · have hu : u 1 = 1 := by simpa using mu_sum 1
    simp [v, hu, hA1, hW.ne']
  · intro d
    by_cases hd : d ∈ S
    · have hA : 0 ≤ A d := Finset.sum_nonneg (fun n _ => hw n)
      have hp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      dsimp only [v]
      rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos hW]
      calc
        _ ≤ (d : ℝ) * (1 * A d / W) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_u (Finset.mem_filter.mp hd).2) hA) hW.le)
          (Nat.cast_nonneg _)
        _ = ((d : ℝ) * A d) / W := by ring
        _ ≤ 1 := (div_le_one hW).mpr (major d (Nat.ne_of_gt hp))
    · simp [outside d hd]
  · intro r hr
    have expand (d : ℕ) : (if r ∣ d then v d else 0) =
        (∑ n ∈ S, (if r ∣ d ∧ d ∣ n then u d else 0) * w n) / W := by
      by_cases e : r ∣ d
      · rw [if_pos e]
        dsimp only [v, A, R]
        rw [Finset.sum_filter, Finset.mul_sum]
        apply congrArg (· / W)
        apply Finset.sum_congr rfl
        intro n _
        by_cases hd : d ∣ n <;> simp [e, hd]
      · simp [e]
    calc
      _ = (∑ d ∈ D, ∑ n ∈ S, (if r ∣ d ∧ d ∣ n then u d else 0) * w n) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun d _ => expand d
      _ = (∑ n ∈ S, (if r = n then u r else 0) * w n) / W := by
        rw [Finset.sum_comm]
        apply congrArg (· / W)
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.sum_mul, inner r n hr hn]
      _ = _ := by
        by_cases hs : r ∈ S
        · simp [ite_mul, hs, w, div_eq_mul_inv]
        · have hns : ¬ Squarefree r := fun h => hs (Finset.mem_filter.mpr ⟨hr, h⟩)
          have hu : u r = 0 := by simp [u, moebius_eq_zero_of_not_squarefree hns]
          simp [hu]



end Problem
