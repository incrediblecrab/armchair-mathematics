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

private theorem selberg_mu_divisor_sum (q : ℕ) (hq : 0 < q) :
    (∑ a ∈ q.divisors, ArithmeticFunction.moebius a) =
      if q = 1 then (1 : ℤ) else 0 := by
  classical
  have oneq : (1 : ArithmeticFunction ℤ) q = if q = 1 then 1 else 0 := by
    first | rfl | simp [ArithmeticFunction.one_apply, eq_comm]
  refine Eq.trans ?_ oneq
  first
  | simpa only [ArithmeticFunction.mul_coe_zeta_apply] using
      congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
  | simpa only [ArithmeticFunction.coe_zeta_mul_apply] using
      congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.coe_zeta_mul_moebius
  | let Z : ArithmeticFunction ℤ := by
      first | exact ArithmeticFunction.zeta | exact ArithmeticFunction.zeta ℤ
    have conv : ArithmeticFunction.moebius * Z = 1 := by
      dsimp only [Z]
      first
      | exact ArithmeticFunction.moebius_mul_coe_zeta
      | exact ArithmeticFunction.moebius_mul_zeta
      | simpa only [mul_comm] using ArithmeticFunction.coe_zeta_mul_moebius
      | simp <;> done
      | exact?
      | rw [mul_comm]; exact?
    have evalZ (f : ArithmeticFunction ℤ) :
        (f * Z) q = ∑ a ∈ q.divisors, f a := by
      dsimp only [Z]
      first
      | exact ArithmeticFunction.mul_coe_zeta_apply f q
      | exact ArithmeticFunction.mul_zeta_apply f q
      | simpa only [mul_comm] using ArithmeticFunction.coe_zeta_mul_apply f q
      | simp <;> done
      | exact?
      | symm; exact?
      | rw [mul_comm]; exact?
      | rw [mul_comm]; symm; exact?
      | rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal]
        apply Finset.sum_congr rfl
        intro a ha
        have hd := (Nat.mem_divisors.mp ha).1
        have hn : q / a ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_dvd_of_pos hd hq)).ne'
        simp [ArithmeticFunction.zeta_apply, hn]
    exact (evalZ _).symm.trans (congrArg (fun f : ArithmeticFunction ℤ => f q) conv)

open scoped Classical in
private theorem selberg_packing_bound (M d : ℕ) (hd : 0 < d)
    (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ 1) :
    let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
    let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
    |(d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), u n * w n) /
        (∑ n ∈ S, w n)| ≤ 1 := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
  let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
  let B := S.filter (fun n => d ∣ n)
  change |(d : ℝ) * (∑ n ∈ B, u n * w n) / (∑ n ∈ S, w n)| ≤ 1
  let P := B ×ˢ d.divisors
  let f : ℕ × ℕ → ℕ := fun x => x.1 / x.2
  have data (x : ℕ × ℕ) (hx : x ∈ P) :
      f x ∈ S ∧ x.2 ∣ d ∧ d ∣ x.1 ∧ x.2 * f x = x.1 ∧ Nat.Coprime x.2 (f x) := by
    have hx' : x.1 ∈ B ∧ x.2 ∈ d.divisors := Finset.mem_product.mp hx
    have hn : x.1 ∈ S ∧ d ∣ x.1 := Finset.mem_filter.mp hx'.1
    have hs : x.1 ∈ Finset.Icc 1 M ∧ Squarefree x.1 := Finset.mem_filter.mp hn.1
    have hp : 0 < x.1 := (Finset.mem_Icc.mp hs.1).1
    have ha : x.2 ∣ d := (Nat.mem_divisors.mp hx'.2).1
    have hm : x.2 * f x = x.1 := Nat.mul_div_cancel' (dvd_trans ha hn.2)
    have hf : f x ∣ x.1 := ⟨x.2, hm.symm.trans (Nat.mul_comm _ _)⟩
    have hfp : 0 < f x := Nat.pos_of_dvd_of_pos hf hp
    have hc : Nat.Coprime x.2 (f x) := by
      let g := Nat.gcd x.2 (f x)
      have hg : g * g ∣ x.1 := by
        calc
          g * g ∣ x.2 * f x := Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          _ = x.1 := hm
      have hg' : IsUnit g := hs.2 g (by simpa only [pow_two] using hg)
      change g = 1
      simpa using hg'
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfp, ?_⟩, ?_⟩, ha, hn.2, hm, hc⟩
    · exact (Nat.le_of_dvd hp hf).trans (Finset.mem_Icc.mp hs.1).2
    · exact fun k hk => hs.2 k (dvd_trans hk hf)
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨_, hxd, hdx, hmx, hcx⟩ := data x hx
    obtain ⟨_, hyd, hdy, hmy, hcy⟩ := data y hy
    have hab : x.2 ∣ y.2 := hcx.dvd_of_dvd_mul_right (by
      rw [he, hmy]
      exact dvd_trans hxd hdy)
    have hba : y.2 ∣ x.2 := hcy.dvd_of_dvd_mul_right (by
      rw [← he, hmx]
      exact dvd_trans hyd hdx)
    have h₂ := Nat.dvd_antisymm hab hba
    exact Prod.ext (by rw [← hmx, ← hmy, h₂, he]) h₂
  have hweight (x : ℕ × ℕ) (hx : x ∈ P) :
      (x.2.totient : ℝ) * w x.1 = w (f x) := by
    obtain ⟨hf, ha, _, hm, hc⟩ := data x hx
    have hap := Nat.pos_of_dvd_of_pos ha hd
    have hfp : 0 < f x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have haφ : (0 : ℝ) < (x.2.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hap
    have hfφ : (0 : ℝ) < ((f x).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hfp
    have hmφ : x.1.totient = x.2.totient * (f x).totient :=
      (congrArg Nat.totient hm.symm).trans (Nat.totient_mul hc)
    simp only [w, hmφ, Nat.cast_mul]
    field_simp [haφ.ne', hfφ.ne']
  have hsum : (∑ a ∈ d.divisors, (a.totient : ℝ)) = d := by
    exact_mod_cast Nat.sum_totient d
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : 0 ≤ ∑ n ∈ S, w n := Finset.sum_nonneg fun n _ => hw n
  rw [abs_div, abs_of_nonneg hW]
  by_cases hz : (∑ n ∈ S, w n) = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne hW (Ne.symm hz))).mpr
  rw [one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc
    (d : ℝ) * |∑ n ∈ B, u n * w n| ≤ (d : ℝ) * ∑ n ∈ B, w n := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        |∑ n ∈ B, u n * w n| ≤ ∑ n ∈ B, |u n * w n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ B, w n := by
          apply Finset.sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (hw n)]
          simpa using mul_le_mul_of_nonneg_right (hu n) (hw n)
    _ = ∑ n ∈ B, ∑ a ∈ d.divisors, (a.totient : ℝ) * w n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_mul, hsum]
    _ = ∑ x ∈ P, (x.2.totient : ℝ) * w x.1 := by dsimp only [P]; rw [Finset.sum_product]
    _ = ∑ x ∈ P, w (f x) := Finset.sum_congr rfl hweight
    _ = ∑ n ∈ P.image f, w n := by
      rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
    _ ≤ ∑ n ∈ S, w n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        exact (data x hx).1
      · exact fun n _ _ => hw n

private theorem selberg_invert_rows (M : ℕ) (m v : ℕ → ℝ)
    (hm : ∀ q : ℕ, 0 < q →
      (∑ a ∈ q.divisors, m a) = if q = 1 then 1 else 0)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 M) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d => r ∣ d),
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n), m (n / d) * v n) = v r := by
  classical
  let I := Finset.Icc 1 M
  have hrI : r ∈ I := hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have kernel (n : ℕ) (hn : n ∈ I) :
      (∑ d ∈ I.filter (fun d => r ∣ d ∧ d ∣ n), m (n / d)) =
        if n = r then 1 else 0 := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    let D := I.filter (fun d => r ∣ d ∧ d ∣ n)
    let f : ℕ → ℕ := fun d => n / d
    have hfact {d : ℕ} (hd : d ∣ n) : d * f d = n := Nat.mul_div_cancel' hd
    have hfpos {d : ℕ} (hd : d ∣ n) : 0 < f d :=
      Nat.div_pos (Nat.le_of_dvd hnpos hd) (Nat.pos_of_dvd_of_pos hd hnpos)
    by_cases hrn : r ∣ n
    · obtain ⟨q, hnq⟩ := hrn
      have hqpos : 0 < q := by
        by_contra h
        have hz : q = 0 := by omega
        simp [hz] at hnq
        omega
      have hinj : Set.InjOn f (D : Set ℕ) := by
        intro a ha b hb he
        have ha' : a ∣ n := (Finset.mem_filter.mp ha).2.2
        have hb' : b ∣ n := (Finset.mem_filter.mp hb).2.2
        apply Nat.eq_of_mul_eq_mul_right (hfpos ha')
        calc
          a * f a = n := hfact ha'
          _ = b * f a := by rw [he]; exact (hfact hb').symm
      have himage : D.image f = q.divisors := by
        ext k
        constructor
        · intro hk
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
          obtain ⟨a, ha⟩ := hrd
          refine Nat.mem_divisors.mpr ⟨⟨a, ?_⟩, hqpos.ne'⟩
          apply Nat.eq_of_mul_eq_mul_left hrpos
          calc
            r * q = d * f d := hnq.symm.trans (hfact hdn).symm
            _ = r * (f d * a) := by rw [ha]; ring
        · intro hk
          obtain ⟨a, ha⟩ := (Nat.mem_divisors.mp hk).1
          have hN : n = (r * a) * k := by rw [hnq, ha]; ring
          have hd : r * a ∣ n := ⟨k, hN⟩
          have hp : 0 < r * a := Nat.pos_of_dvd_of_pos hd hnpos
          refine Finset.mem_image.mpr ⟨r * a, Finset.mem_filter.mpr ⟨?_, ⟨⟨a, rfl⟩, hd⟩⟩, ?_⟩
          · exact Finset.mem_Icc.mpr
              ⟨hp, (Nat.le_of_dvd hnpos hd).trans (Finset.mem_Icc.mp hn).2⟩
          · apply Nat.eq_of_mul_eq_mul_left hp
            exact (hfact hd).trans hN
      have hq1 : q = 1 ↔ n = r := by
        constructor
        · intro h
          simpa [h] using hnq
        · intro h
          apply Nat.eq_of_mul_eq_mul_left hrpos
          simpa only [mul_one] using hnq.symm.trans h
      calc
        (∑ d ∈ D, m (n / d)) = ∑ k ∈ D.image f, m k := by
          rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
        _ = ∑ k ∈ q.divisors, m k := by rw [himage]
        _ = _ := by simpa only [hq1] using hm q hqpos
    · have hne : n ≠ r := by rintro rfl; exact hrn dvd_rfl
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
      exact (hrn (dvd_trans hrd hdn)).elim
  change (∑ d ∈ I.filter (fun d => r ∣ d),
    ∑ n ∈ I.filter (fun n => d ∣ n), m (n / d) * v n) = v r
  calc
    _ = ∑ d ∈ I, ∑ n ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : r ∣ d <;> simp [h, Finset.sum_filter]
    _ = ∑ n ∈ I, ∑ d ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 :=
      Finset.sum_comm
    _ = ∑ n ∈ I, (if n = r then (1 : ℝ) else 0) * v n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← kernel n hn, Finset.sum_mul, Finset.sum_filter]
    _ = (if r = r then (1 : ℝ) else 0) * v r := by
      apply Finset.sum_eq_single r
      · intro b _ hbr
        simp [hbr]
      · intro h
        exact (h hrI).elim
    _ = v r := by simp

open scoped Classical in
theorem selberg_bounded_gcd_diagonal_witness (M : ℕ) (hM : 1 ≤ M) :
    let I := Finset.Icc 1 M
    let S := I.filter (fun n : ℕ => Squarefree n)
    let W := ∑ n ∈ S, 1 / (n.totient : ℝ)
    ∃ b : ℕ → ℝ, b 1 = 1 ∧ (∀ d : ℕ, |b d| ≤ 1) ∧
      (∑ h ∈ I, ∑ k ∈ I, (Nat.gcd h k : ℝ) * (b h / h) * (b k / k)) = 1 / W := by
  classical
  let I := Finset.Icc 1 M
  let S := I.filter (fun n : ℕ => Squarefree n)
  let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
  let W := ∑ n ∈ S, w n
  let m : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℤ)
  let v : ℕ → ℝ := fun n => if Squarefree n then m n * w n else 0
  let c : ℕ → ℝ := fun d => ∑ n ∈ I.filter (fun n => d ∣ n), m (n / d) * v n
  let b : ℕ → ℝ := fun d => (d : ℝ) * c d / W
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by simp⟩
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : W ≠ 0 := by
    have h : w 1 ≤ W := Finset.single_le_sum (fun n _ => hw n) h1S
    have hw1 : w 1 = 1 := by simp [w]
    rw [hw1] at h
    linarith
  have hmabs (n : ℕ) : |m n| = if Squarefree n then 1 else 0 := by
    by_cases hs : Squarefree n <;> simp [m, ArithmeticFunction.moebius, hs, abs_pow]
  have hmle (n : ℕ) : |m n| ≤ 1 := by rw [hmabs]; split <;> norm_num
  have hmsq (n : ℕ) (hs : Squarefree n) : m n ^ 2 = 1 := by
    rw [← sq_abs, hmabs, if_pos hs]
    norm_num
  have hm (q : ℕ) (hq : 0 < q) :
      (∑ a ∈ q.divisors, m a) = if q = 1 then 1 else 0 := by
    have hi := selberg_mu_divisor_sum q hq
    dsimp only [m]
    by_cases he : q = 1 <;> simp only [he, if_true, if_false] at hi ⊢ <;> exact_mod_cast hi
  have hc (d : ℕ) :
      c d = ∑ n ∈ S.filter (fun n => d ∣ n), (m (n/d) * m n) * w n := by
    dsimp only [c, S, v]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hs : Squarefree n <;> by_cases hd : d ∣ n <;> simp [hs, hd, mul_assoc]
  have hc1 : c 1 = W := by
    rw [hc]
    have hF : S.filter (fun n => 1 ∣ n) = S := by simp
    rw [hF]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.div_one, ← pow_two, hmsq n (Finset.mem_filter.mp hn).2, one_mul]
  refine ⟨b, by simp [b, hc1, hW], ?_, ?_⟩
  · intro d
    by_cases hd : d = 0
    · simp [hd, b]
    have hu (n : ℕ) : |m (n/d) * m n| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hmle (n/d)) (hmle n) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    change |(d : ℝ) * c d / W| ≤ 1
    rw [hc]
    exact selberg_packing_bound M d (Nat.pos_of_ne_zero hd) _ hu
  · let x : ℕ → ℝ := fun d => b d / d
    let A : ℕ → ℕ → ℝ := fun r d => if r ∣ d then x d else 0
    have row (r : ℕ) (hr : r ∈ I) : (∑ d ∈ I, A r d) = v r / W := by
      calc
        _ = ∑ d ∈ I.filter (fun d => r ∣ d), x d := by rw [Finset.sum_filter]
        _ = (∑ d ∈ I.filter (fun d => r ∣ d), c d) / W := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro d hd
          have hp : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
          dsimp only [x, b]
          field_simp [hd', hW]
        _ = v r / W := congrArg (fun t : ℝ => t / W) (selberg_invert_rows M m v hm hr)
    have entry (h k : ℕ) (hh : h ∈ I) :
        (Nat.gcd h k : ℝ) * x h * x k = ∑ r ∈ I, (r.totient : ℝ) * A r h * A r k := by
      have hp : 0 < h := (Finset.mem_Icc.mp hh).1
      have hgp : 0 < Nat.gcd h k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left h k) hp
      have hdiv : I.filter (fun r => r ∣ h ∧ r ∣ k) = (Nat.gcd h k).divisors := by
        ext r
        constructor
        · intro hr
          obtain ⟨hrh, hrk⟩ := (Finset.mem_filter.mp hr).2
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hrh hrk, hgp.ne'⟩
        · intro hr
          have hg := (Nat.mem_divisors.mp hr).1
          have hrh := dvd_trans hg (Nat.gcd_dvd_left h k)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hrh hp,
            (Nat.le_of_dvd hp hrh).trans (Finset.mem_Icc.mp hh).2⟩,
            hrh, dvd_trans hg (Nat.gcd_dvd_right h k)⟩
      have hg : (∑ r ∈ (Nat.gcd h k).divisors, (r.totient : ℝ)) = Nat.gcd h k := by
        exact_mod_cast Nat.sum_totient (Nat.gcd h k)
      calc
        _ = (∑ r ∈ I.filter (fun r => r ∣ h ∧ r ∣ k), (r.totient : ℝ)) * x h * x k := by
          rw [hdiv, hg]
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          by_cases h₁ : r ∣ h <;> by_cases h₂ : r ∣ k <;> simp [A, h₁, h₂]
    have energy (r : ℕ) (hr : r ∈ I) : (r.totient : ℝ) * (v r / W)^2 =
        if Squarefree r then w r / W^2 else 0 := by
      by_cases hs : Squarefree r
      · have hp : 0 < r := (Finset.mem_Icc.mp hr).1
        have hf : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
        simp only [v, hs, if_true, div_pow, mul_pow, hmsq r hs, one_mul, w]
        field_simp [hf, hW] <;> ring
      · simp [v, hs]
    change (∑ h ∈ I, ∑ k ∈ I, (Nat.gcd h k : ℝ) * x h * x k) = 1 / W
    calc
      _ = ∑ h ∈ I, ∑ k ∈ I, ∑ r ∈ I, (r.totient : ℝ) * A r h * A r k := by
        apply Finset.sum_congr rfl
        intro h hh
        exact Finset.sum_congr rfl (fun k _ => entry h k hh)
      _ = ∑ h ∈ I, ∑ r ∈ I, ∑ k ∈ I, (r.totient : ℝ) * A r h * A r k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ r ∈ I, ∑ h ∈ I, ∑ k ∈ I, (r.totient : ℝ) * A r h * A r k := Finset.sum_comm
      _ = ∑ r ∈ I, (r.totient : ℝ) * (∑ d ∈ I, A r d)^2 := by
        apply Finset.sum_congr rfl
        intro r _
        calc
          _ = ∑ h ∈ I, ((r.totient : ℝ) * A r h) * ∑ k ∈ I, A r k := by
            simp only [Finset.mul_sum]
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
      _ = ∑ r ∈ I, if Squarefree r then w r / W^2 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [row r hr, energy r hr]
      _ = ∑ r ∈ S, w r / W^2 := by
        change _ = ∑ r ∈ I.filter (fun r : ℕ => Squarefree r), w r / W^2
        conv_rhs => rw [Finset.sum_filter]
      _ = W / W^2 := by
        change _ = (∑ r ∈ S, w r) / W^2
        rw [Finset.sum_div]
      _ = 1 / W := by field_simp [hW] <;> ring



end Problem
