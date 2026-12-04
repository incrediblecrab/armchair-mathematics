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

-- from e09/library/l00
namespace GramModThree

def phase2 (k : ℕ) : ℤ := if k % 3 = 1 then 2 else -1

theorem bin_bound (k : ℕ) :
    4 + 4 * phase2 k ≤ 3 * (k : ℤ) + 9 * (if k = 1 then (1 : ℤ) else 0) := by
  unfold phase2
  split_ifs <;> omega

theorem mesh_bound {M : ℕ} (K : Fin M → ℕ) :
    4 * (M : ℤ) + 4 * (∑ j, phase2 (K j)) ≤
      3 * (∑ j, (K j : ℤ)) + 9 * (∑ j, if K j = 1 then (1 : ℤ) else 0) := by
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℤ) 4] using
    (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin M) _ => bin_bound (K j)))

end GramModThree

-- from e10/library/l00
namespace OrderSelector

open Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

def sharp (g : ℂ → ℂ) (z : ℂ) : ℂ := conj (g (conj z))

def energy {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, f i z * sharp (f i) z

def A (F : ℂ → ℂ) (k : ℕ) : ℂ → ℂ :=
  energy (fun j : Fin (k+1) => iteratedDeriv (j : ℕ) F)

private theorem conj_tends (r : ℝ) :
    Tendsto (starRingEnd ℂ) (𝓝 (r : ℂ)) (𝓝 (r : ℂ)) := by
  simpa only [Complex.conj_ofReal] using Complex.continuous_conj.tendsto (r : ℂ)

theorem analytic_sharp {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticAt ℂ g (r : ℂ)) :
    AnalyticAt ℂ (sharp g) (r : ℂ) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(conj_tends r).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with z hz
  change DifferentiableAt ℂ g (conj z) at hz
  change DifferentiableAt ℂ (conj ∘ g ∘ conj) z
  have H : DifferentiableAt ℂ (conj ∘ g ∘ conj) (conj (conj z)) := hz.conj_conj
  rwa [show conj (conj z) = z by simp] at H

private theorem analytic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) r) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem energy_order {ι : Type*} [Fintype ι] {r : ℝ} {d : ℕ} (f b : ι → ℂ → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) (r : ℂ))
    (hfactor : ∀ i, f i =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^d * b i z)
    (hnz : ∃ i, b i r ≠ 0) :
    analyticOrderAt (energy f) (r : ℂ) = ((2*d : ℕ) : ℕ∞) := by
  classical
  have ha : AnalyticAt ℂ (energy b) (r : ℂ) :=
    analytic_sum Finset.univ _ fun i => (hb i).mul (analytic_sharp (hb i))
  obtain ⟨i₀, hi₀⟩ := hnz
  have hp : 0 < ∑ i, ‖b i (r : ℂ)‖^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hval : energy b (r : ℂ) = ((∑ i, ‖b i (r : ℂ)‖^2 : ℝ) : ℂ) := by
    simp [energy, sharp, Complex.mul_conj, Complex.sq_norm]
  have hu : energy b (r : ℂ) ≠ 0 := by rw [hval]; exact_mod_cast hp.ne'
  have hall : ∀ᶠ z in 𝓝 (r : ℂ), ∀ i, f i z = (z-r)^d * b i z :=
    Filter.eventually_all.mpr hfactor
  have heq : energy f =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(2*d) * energy b z := by
    filter_upwards [hall, (conj_tends r).eventually hall] with z hz hw
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold sharp
    rw [hz i, hw i]
    simp [two_mul, pow_add] <;> ring
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hf := (((ht.pow (2*d)).mul ha).congr heq.symm)
  apply hf.analyticOrderAt_eq_natCast.mpr
  refine ⟨energy b, ha, hu, ?_⟩
  filter_upwards [heq] with z hz
  exact hz

theorem peel_one {r : ℂ} {g : ℂ → ℂ} (n : ℕ) (hg : AnalyticAt ℂ g r)
    (hu : g r ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      deriv (fun z : ℂ => (z-r)^(n+1)*g z) =ᶠ[𝓝 r] fun z => (z-r)^n*b z := by
  let b := fun z : ℂ => ((n : ℂ)+1)*g z + (z-r)*deriv g z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  have hc0 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨b, (hc.mul hg).add (ht.mul hg.deriv), ?_, ?_⟩
  · simpa [b] using mul_ne_zero hc0 hu
  · filter_upwards [hg.eventually_analyticAt] with z hz
    have hd : HasDerivAt (fun w : ℂ => w-r) 1 z := by
      simpa using (hasDerivAt_id z).sub_const r
    calc
      _ = _ := ((hd.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [b, pow_succ]; ring

private theorem jet_factor {F g : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g r) (hu : g r ≠ 0)
    (hF : F =ᶠ[𝓝 r] fun z => (z-r)^m*g z) (j : ℕ) (hj : j ≤ m) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      iteratedDeriv j F =ᶠ[𝓝 r] fun z => (z-r)^(m-j)*b z := by
  induction j with
  | zero => exact ⟨g, hg, hu, by simpa using hF⟩
  | succ j ih =>
    obtain ⟨b, hb, hb₀, he⟩ := ih (by omega)
    rw [show m-j = (m-(j+1))+1 by omega] at he
    obtain ⟨c, hc, hc₀, he'⟩ := peel_one (m-(j+1)) hb hb₀
    exact ⟨c, hc, hc₀, by rw [iteratedDeriv_succ]; exact he.deriv.trans he'⟩

private theorem jet_analytic {F : ℂ → ℂ} {r : ℂ} (hF : AnalyticAt ℂ F r) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j F) r := by
  induction j with
  | zero => simpa using hF
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem order_A {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) (k : ℕ) :
    analyticOrderAt (A F k) (r : ℂ) = ((2*(m-k) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨g, hg, hu, hfg⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hfg
  have hw (i : Fin (k+1)) : ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv (i : ℕ) F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      ((i : ℕ) = min k m → b r ≠ 0) := by
    let j : ℕ := i
    have hjk : j ≤ k := Nat.le_of_lt_succ i.isLt
    change ∃ b : ℂ → ℂ, AnalyticAt ℂ b (r : ℂ) ∧
      (iteratedDeriv j F =ᶠ[𝓝 (r : ℂ)] fun z => (z-r)^(m-k)*b z) ∧
      (j = min k m → b r ≠ 0)
    by_cases hjm : j ≤ m
    · obtain ⟨c, hc, hc₀, he⟩ := jet_factor hg hu hfg j hjm
      have ht : AnalyticAt ℂ (fun z : ℂ => z-r) (r : ℂ) :=
        analyticAt_id.sub analyticAt_const
      refine ⟨fun z => (z-r)^(m-j-(m-k))*c z, (ht.pow _).mul hc, ?_, ?_⟩
      · filter_upwards [he] with z hz
        rw [hz, ← mul_assoc, ← pow_add, show m-k+(m-j-(m-k)) = m-j by omega]
      · intro hj
        have hzero : m-j-(m-k) = 0 := by omega
        simpa [hzero] using hc₀
    · refine ⟨iteratedDeriv j F, jet_analytic hF j, ?_, ?_⟩
      · simp [show m-k = 0 by omega]
      · intro hj; exfalso; omega
  choose b hb he hu' using hw
  let i₀ : Fin (k+1) := ⟨min k m, by omega⟩
  exact energy_order _ b hb he ⟨i₀, hu' i₀ rfl⟩

theorem selector {F : ℂ → ℂ} {r : ℝ} {m : ℕ} (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = (m : ℕ∞)) :
    ((analyticOrderAt (A F 0) (r : ℂ)).toNat : ℤ) -
      2*((analyticOrderAt (A F 1) (r : ℂ)).toNat : ℤ) +
      ((analyticOrderAt (A F 2) (r : ℂ)).toNat : ℤ) =
      if m = 1 then 2 else 0 := by
  rw [order_A hF hm 0, order_A hF hm 1, order_A hF hm 2]
  simp only [ENat.toNat_natCast]
  split_ifs <;> omega

end
end OrderSelector

-- from e10/library/l01
namespace SelectorKernel

open Filter Topology MeasureTheory

noncomputable section

def kernel (h x : ℝ) := Real.log (1 + h^2/x^2)

def primitive (h x : ℝ) :=
  x * Real.log (x^2+h^2) - 2*(x*Real.log x) + 2*h*Real.arctan (x/h)

theorem log_split {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    kernel h x = Real.log (x^2+h^2) - 2*Real.log x := by
  unfold kernel
  rw [show 1+h^2/x^2 = (x^2+h^2)/x^2 by field_simp [hx]]
  rw [Real.log_div (by positivity) (pow_ne_zero 2 hx), Real.log_pow]
  norm_num

theorem primitive_deriv {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    HasDerivAt (primitive h) (kernel h x) x := by
  have hq : HasDerivAt (fun y : ℝ => y^2+h^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (h^2)
  have hq0 : x^2+h^2 ≠ 0 := by positivity
  have ha := (Real.hasDerivAt_arctan (x/h)).comp x ((hasDerivAt_id x).div_const h)
  have hd := (((hasDerivAt_id x).mul (hq.log hq0)).sub
    (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx)).const_mul 2)).add
    (ha.const_mul (2*h))
  rw [log_split hh hx]
  convert hd using 1 <;> first | rfl | (dsimp; field_simp [hx, hh.ne', hq0] <;> ring)

theorem kernel_bounds (h x : ℝ) : 0 ≤ kernel h x ∧ kernel h x ≤ h^2/x^2 := by
  unfold kernel
  have hq : 0 ≤ h^2/x^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨Real.log_nonneg (by linarith),
    by simpa using Real.log_le_sub_one_of_pos (show 0 < 1+h^2/x^2 by linarith)⟩

theorem continuous_primitive {h : ℝ} (hh : 0 < h) : Continuous (primitive h) := by
  have hc : Continuous (fun x : ℝ => x^2+h^2) :=
    (continuous_id.pow 2).add continuous_const
  have hq : Continuous (fun x : ℝ => Real.log (x^2+h^2)) :=
    hc.log (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne')
  exact ((continuous_id.mul hq).sub (continuous_const.mul Real.continuous_mul_log)).add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const h)))

theorem primitive_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (primitive h) atTop (𝓝 (h*Real.pi)) := by
  have hk : Tendsto (fun x : ℝ => x*kernel h x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 0)
      (h := fun x : ℝ => h^2/x) tendsto_const_nhds (tendsto_id.const_div_atTop _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hx.le (kernel_bounds h x).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc
        _ ≤ x*(h^2/x^2) := mul_le_mul_of_nonneg_left (kernel_bounds h x).2 hx.le
        _ = _ := by field_simp [hx.ne'] <;> ring
  have ha : Tendsto (fun x : ℝ => Real.arctan (x/h)) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hh)
  have he : primitive h =ᶠ[atTop] fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [primitive, log_split hh hx.ne']
    ring
  have ht : Tendsto (fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h)) atTop
      (𝓝 (0+2*h*(Real.pi/2))) := hk.add (ha.const_mul (2*h))
  rw [show 0+2*h*(Real.pi/2) = h*Real.pi by ring] at ht
  exact ht.congr' he.symm

theorem right_tail {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    (∫ x in Ioi a, kernel h x) = h*Real.pi - primitive h a := by
  apply integral_Ioi_of_hasDerivAt_of_nonneg (continuous_primitive hh).continuousWithinAt
    (fun x hx => primitive_deriv hh ((ha.trans_lt hx).ne'))
    (fun x _ => (kernel_bounds h x).1) (primitive_atTop hh)

theorem reflected_tail (h a : ℝ) :
    (∫ x in Iic (-a), kernel h x) = ∫ x in Ioi a, kernel h x := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ x : ℝ, (Ioi a).indicator (kernel h) (-x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : a < -x
      · have hy : x < -a := by linarith
        simp [Set.indicator, hx, hy, kernel]
      · have hy : ¬ x < -a := by linarith
        simp [Set.indicator, hx, hy]
    _ = _ := integral_neg_eq_self _ _

theorem half_integrals {h : ℝ} (hh : 0 < h) :
    (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi ∧
    (∫ x in Iic (0 : ℝ), kernel h x) = h*Real.pi := by
  have hr : (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi := by
    simpa [primitive] using right_tail hh (le_refl (0 : ℝ))
  exact ⟨hr, by simpa using (reflected_tail h 0).trans hr⟩

theorem integrable_kernel {h : ℝ} (hh : 0 < h) : Integrable (kernel h) := by
  have hi {s : Set ℝ} (hs : (∫ x in s, kernel h x) = h*Real.pi) :
      IntegrableOn (kernel h) s := by
    by_contra hn
    rw [integral_undef hn] at hs
    exact (mul_pos hh Real.pi_pos).ne' hs.symm
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H : IntegrableOn (kernel h) (Iic (0 : ℝ) ∪ (Iic (0 : ℝ))ᶜ) :=
    (hi hl).union (by simpa only [compl_Iic] using hi hr)
  simpa using H

theorem scalar_integral {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, Real.log (1+h^2/x^2)) = 2*Real.pi*h := by
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, hr, hl] at H
  change (∫ x : ℝ, kernel h x) = _
  linarith

theorem window_mass {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    (∫ x in Ioc (-b) a, kernel h x) = primitive h a + primitive h b := by
  have H := integral_add_compl (s := Iic a) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, right_tail hh ha] at H
  have H' := H.trans (scalar_integral hh)
  have hs : Ioc (-b) a = Iic a \ Iic (-b) := by
    ext x
    simp [and_comm]
  have hba : Iic (-b) ⊆ Iic a := by
    intro x hx
    exact (show x ≤ -b from hx).trans (show -b ≤ a by linarith)
  rw [hs, setIntegral_diff measurableSet_Iic (integrable_kernel hh).integrableOn hba,
    reflected_tail h b, right_tail hh hb]
  linarith only [H']

end
end SelectorKernel

-- from e10/library/l02
namespace EtaCrossings

open Complex Set Filter Metric MeasureTheory
open scoped Topology

theorem divisor_nat_on_disk {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hcR : c ∈ closedBall c R)
    (hc : f c ≠ 0) (hz : z ∈ closedBall c R) :
    ∃ k : ℕ, MeromorphicOn.divisor f (closedBall c R) z = (k : ℤ) ∧
      (f z = 0 → 1 ≤ k) := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    exact hc (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_closedBall hz (analyticOrderAt_eq_top.mp ht) hcR)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ENat) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  refine ⟨k, ?_, ?_⟩
  · rw [hf.meromorphicOn.divisor_apply hz, (hf z hz).meromorphicOrderAt_eq, ← hk]
    rfl
  · intro hzero
    by_contra! hbad
    have hk0 : k = 0 := by omega
    have ha0 : analyticOrderAt f z = 0 := by simp [← hk, hk0]
    exact (analyticOrderAt_eq_zero.mp ha0).elim (fun h => h (hf z hz)) (fun h => h hzero)

theorem disk_crossing_bound {f : ℂ → ℂ} {c : ℂ} (t : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7 / 4)))
    (hcenter : 1 / 4 ≤ ‖f c‖)
    (houter : ∀ z ∈ sphere c (7 / 4), ‖f z‖ ≤ 4 * (|t| + 4))
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c (3 / 2) ∧ f z = 0) :
    (S.card : ℝ) * Real.log (7 / 6) ≤ Real.log (16 * (|t| + 4)) := by
  classical
  let R : ℝ := 7 / 4
  let M : ℝ := 4 * (|t| + 4)
  have hR : 0 ≤ R := by norm_num [R]
  have ha := abs_of_nonneg hR
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg t]
  have hc : f c ≠ 0 := by
    intro he
    rw [he, norm_zero] at hcenter
    norm_num at hcenter
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  let D := MeromorphicOn.divisor f (closedBall c R)
  let w := fun z : ℂ => (D z : ℝ) * Real.log (R * ‖c - z‖⁻¹)
  have hfin := D.finiteSupport (isCompact_closedBall c R)
  let F := hfin.toFinset
  have hF (z : ℂ) : z ∈ F ↔ D z ≠ 0 := hfin.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ F) : z ∈ closedBall c R :=
    D.supportWithinDomain ((hF z).mp hz)
  have hd {z : ℂ} {a : ℝ} (hz : z ∈ closedBall c a) : ‖c - z‖ ≤ a := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have hratio {z : ℂ} (hz : z ≠ c) {L : ℝ} (h : L * ‖c-z‖ ≤ R) :
      L ≤ R * ‖c-z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))).mpr h
  have hposz (z : ℂ) (hz : z ∈ S) : 1 ≤ D z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hzR : z ∈ closedBall c R :=
      closedBall_subset_closedBall (by norm_num [R] : (3 / 2 : ℝ) ≤ R) hzi
    obtain ⟨k, hk, hpos⟩ := divisor_nat_on_disk hf hcR hc hzR
    change (1 : ℤ) ≤ MeromorphicOn.divisor f (closedBall c R) z
    rw [hk]
    exact_mod_cast hpos hz0
  have hsub : S ⊆ F := by
    intro z hz
    exact (hF z).mpr (by have := hposz z hz; omega)
  have hlow (z : ℂ) (hz : z ∈ S) : Real.log (7/6) ≤ w z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hne : z ≠ c := fun he => hc (he ▸ hz0)
    have hr : 7/6 ≤ R * ‖c-z‖⁻¹ := hratio hne (by dsimp [R]; linarith [hd hzi])
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 7/6) hr
    have h1 : (1 : ℝ) ≤ (D z : ℝ) := by exact_mod_cast hposz z hz
    exact hl.trans (le_mul_of_one_le_left
      ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7/6)).trans hl) h1)
  have hnon (z : ℂ) (hz : z ∈ F) : 0 ≤ w z := by
    by_cases he : z = c
    · simp [w, he]
    obtain ⟨k, hk, _⟩ := divisor_nat_on_disk hf hcR hc (hb z hz)
    have hD : 0 ≤ D z := by change 0 ≤ MeromorphicOn.divisor _ _ _; rw [hk]; positivity
    exact mul_nonneg (by exact_mod_cast hD)
      (Real.log_nonneg (hratio he (by simpa using hd (hb z hz))))
  have hcount : (S.card : ℝ) * Real.log (7/6) ≤ ∑ᶠ z, w z := by
    rw [finsum_eq_sum_of_support_subset w (s := F) (by
      intro z hz
      apply (hF z).mpr
      intro he
      exact hz (by simp [w, he]))]
    calc
      _ = ∑ z ∈ S, Real.log (7/6) := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, w z := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnon z hz)
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [ha]
  have hj := hf'.circleAverage_log_norm (R := R) hc
  rw [ha] at hj
  change Real.circleAverage (fun z => Real.log ‖f z‖) c R =
    (∑ᶠ z, w z) + Real.log ‖f c‖ at hj
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [ha]
    intro z hz
    exact hf.meromorphicOn z (mem_sphere.mp hz).le
  have hu : Real.circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
    rw [← Real.circleAverage_const (Real.log M) c R]
    apply Real.circleAverage_mono hi (ContinuousOn.circleIntegrable hR continuousOn_const)
    intro z hz
    rw [ha] at hz
    by_cases he : f z = 0
    · simpa [he] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr he) (houter z hz)
  rw [hj] at hu
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hcenter
  calc
    _ ≤ Real.log M - Real.log (1/4) := by linarith
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num)]
      congr 1
      dsimp [M]
      ring

theorem paired_term_bound {s : ℂ} (hs : 0 < s.re) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤
      ‖s‖ / s.re * (a ^ (-s.re) - b ^ (-s.re)) := by
  have hxpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hns : -s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hns' : -s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  let g := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1)
  have hcont : ContinuousOn g (uIcc a b) := by
    intro x hx
    exact (continuousAt_const.mul
      (hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns').continuousAt).continuousWithinAt
  have dC (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (g x) x :=
    hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns
  have dR (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => -(‖s‖ / s.re) * y ^ (-s.re)) ‖g x‖ x := by
    have hn : ‖g x‖ = ‖s‖ * x ^ (-s.re - 1) := by
      simp only [g, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hxpos x hx),
        Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [hn]
    have hp : HasDerivAt (fun y : ℝ => y ^ (-s.re)) ((-s.re) * x ^ (-s.re - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (hxpos x hx).ne')
    convert hp.const_mul (-(‖s‖ / s.re)) using 1 <;> field_simp [hs.ne'] <;> ring
  have hC := intervalIntegral.integral_eq_sub_of_hasDerivAt dC hcont.intervalIntegrable
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR hcont.norm.intervalIntegrable
  calc
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ = ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ :=
      norm_sub_rev _ _
    _ = ‖∫ x in a..b, g x‖ := by rw [hC]
    _ ≤ ∫ x in a..b, ‖g x‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = _ := by rw [hR]; ring

theorem paired_partial_bound {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ‖((2 * (j : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((2 * (j : ℝ) + 2 : ℝ) : ℂ) ^ (-s)‖) ≤
      ‖s‖ / s.re * (1 - (2 * (N : ℝ) + 1) ^ (-s.re)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring]
    have hterm := paired_term_bound hs (a := 2 * (n : ℝ) + 1) (b := 2 * (n : ℝ) + 2)
      (by positivity) (by linarith)
    have htail : (2 * (n : ℝ) + 3) ^ (-s.re) ≤ (2 * (n : ℝ) + 2) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
    have hm := mul_le_mul_of_nonneg_left htail (div_nonneg (norm_nonneg s) hs.le)
    nlinarith only [ih, hterm, hm]

end EtaCrossings

-- from e11/library/l00
namespace DerivativePencil

open Polynomial

private theorem not_both_zero {U V : ℝ[X]} (h : IsCoprime U V) (r : ℝ) :
    ¬ (U.eval r = 0 ∧ V.eval r = 0) := by
  rintro ⟨hU, hV⟩
  obtain ⟨A, B, hAB⟩ := h
  have he := congrArg (Polynomial.eval r) hAB
  simp [hU, hV] at he

theorem reduced_pencil_ne_zero {U V : ℝ[X]} (h : IsCoprime U V)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Complex.ofReal (U.eval r) -
      Complex.ofReal c * Complex.I * Complex.ofReal (V.eval r) ≠ 0 := by
  intro hz
  have hU : U.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hz
  have hV : c * V.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hz
  exact not_both_zero h r ⟨hU, (mul_eq_zero.mp hV).resolve_left hc.ne'⟩

private theorem residual_at_root {A U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hA : A.eval r ≠ 0) (hcop : IsCoprime U V)
    (h : (C ((m : ℝ) + 1) * A + (X - C r) * A.derivative) * U =
      (X - C r) * A * V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  let B : ℝ[X] := C ((m : ℝ) + 1) * A + (X - C r) * A.derivative
  change B * U = (X - C r) * A * V at h
  have hB : B.eval r = ((m : ℝ) + 1) * A.eval r := by simp [B]
  have hB₀ : B.eval r ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (by positivity) hA
  have he : B.eval r * U.eval r = 0 := by
    simpa using congrArg (Polynomial.eval r) h
  have hU := (mul_eq_zero.mp he).resolve_left hB₀
  have hd := congrArg (fun p : ℝ[X] => p.derivative.eval r) h
  have he' : A.eval r * (((m : ℝ) + 1) * U.derivative.eval r) =
      A.eval r * V.eval r := by
    simpa [derivative_mul, hU, hB, mul_assoc, mul_left_comm, mul_comm] using hd
  have hV := (mul_left_cancel₀ hA he').symm
  refine ⟨hU, hV, ?_⟩
  intro hz
  exact not_both_zero hcop r ⟨hU, by simpa [hz] using hV⟩

theorem reduced_values {P A D U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hfac : P = (X - C r) ^ (m + 1) * A) (hA : A.eval r ≠ 0)
    (hU : P = D * U) (hV : P.derivative = D * V) (hcop : IsCoprime U V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  have hd : P.derivative = (X - C r) ^ m *
      (C ((m : ℝ) + 1) * A + (X - C r) * A.derivative) := by
    rw [hfac, derivative_mul, derivative_pow]
    simp [pow_succ] <;> ring
  have hcross : P.derivative * U = P * V := by
    calc
      P.derivative * U = (D * V) * U := congrArg (· * U) hV
      _ = (D * U) * V := by ring
      _ = P * V := congrArg (· * V) hU.symm
  apply residual_at_root m hA hcop
  apply mul_left_cancel₀ (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))
  calc
    _ = P.derivative * U := by rw [hd]; ring
    _ = P * V := hcross
    _ = _ := by rw [hfac, pow_succ]; ring

end DerivativePencil

-- from e12/library/l00
namespace AffineMoment

open MeasureTheory

noncomputable section

def Q (v : ℝ) : ℝ := 1 - (21 / 20) * v

theorem deriv_Q (v : ℝ) : deriv Q v = -(21 / 20 : ℝ) := by
  have h : HasDerivAt Q (0 - (21 / 20 : ℝ) * 1) v :=
    (hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_id v).const_mul (21 / 20 : ℝ))
  simpa only [mul_one, zero_sub] using h.deriv

def c (θ : ℝ) : ℝ :=
  1 + θ⁻¹ * ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    Real.exp (2*v) * (Q v + (θ * (Q v + deriv Q v)) * u)^2

theorem affine_sq (q b : ℝ) :
    (∫ u : ℝ in 0..1, (q + b*u)^2) = q^2 + q*b + b^2/3 := by
  let F := fun u : ℝ => q^2*u + (q*b)*u^2 + (b^2/3)*u^3
  have hd (x : ℝ) : HasDerivAt F ((q + b*x)^2) x := by
    convert ((((hasDerivAt_id x).const_mul (q^2)).add
      ((hasDerivAt_pow 2 x).const_mul (q*b))).add
      ((hasDerivAt_pow 3 x).const_mul (b^2/3))) using 1 <;>
      first | rfl | (funext y; dsimp [F] <;> ring) | (dsimp [F] <;> ring)
  have hc : Continuous (fun u : ℝ => (q + b*u)^2) := by fun_prop
  simpa [F] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 1))

theorem exp_quad (a b d : ℝ) :
    (∫ v : ℝ in 0..1, Real.exp (2*v) * (a + b*v + d*v^2)) =
      Real.exp 2 * (a/2 + b/4 + d/4) - (a/2 - b/4 + d/4) := by
  let p := fun x : ℝ => (a/2-b/4+d/4) + (b/2-d/2)*x + (d/2)*x^2
  have hp (x : ℝ) : HasDerivAt p (b/2-d/2+d*x) x := by
    convert (((hasDerivAt_const x (a/2-b/4+d/4)).add
      ((hasDerivAt_id x).const_mul (b/2-d/2))).add
      ((hasDerivAt_pow 2 x).const_mul (d/2))) using 1 <;>
      first | rfl | (funext y; dsimp [p] <;> ring) | (dsimp [p] <;> ring)
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (2*y)) (Real.exp (2*x)*2) x := by
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).exp)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (2*y)*p y)
      (Real.exp (2*x)*(a+b*x+d*x^2)) x := by
    convert (he x).mul (hp x) using 1 <;> dsimp [p] <;> ring
  have hc : Continuous (fun x : ℝ => Real.exp (2*x)*(a+b*x+d*x^2)) := by fun_prop
  calc
    _ = Real.exp (2*1)*p 1 - Real.exp (2*0)*p 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable 0 1)
    _ = _ := by simp [p]; ring

theorem c_exact {θ : ℝ} (hθ : θ ≠ 0) :
    c θ = 1 + (401*Real.exp 2-2081)/(1600*θ) + (2*Real.exp 2-800)/1600 +
      θ*(485*Real.exp 2-401)/4800 := by
  let t : ℝ := -(21/20)
  let w := θ*(1+t)
  let a := 1+w+w^2/3
  let b := 2*t+θ*t+t*w+2*w*θ*t/3
  let d := t^2+θ*t^2+(θ*t)^2/3
  have hi (v : ℝ) :
      (∫ u : ℝ in 0..1, Real.exp (2*v) * (Q v + (θ*(Q v + deriv Q v))*u)^2) =
        Real.exp (2*v) * (a + b*v + d*v^2) := by
    rw [intervalIntegral.integral_const_mul, affine_sq, deriv_Q]
    dsimp [a,b,d,w,t,Q]
    ring
  unfold c
  simp_rw [hi]
  rw [exp_quad]
  dsimp [a,b,d,w,t]
  field_simp [hθ] <;> ring

theorem numerical_certificate :
    0 < c (499/1000) ∧ c (499/1000) < 1946/1000 ∧
      (1946/1000 : ℝ) < Real.exp (2/3) := by
  have hu : Real.exp 1 < 27183/10000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hl : (2718/1000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu₂ := mul_self_lt_mul_self (Real.exp_pos 1).le hu
  have hl₂ := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2718/1000) hl
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hh : Real.exp (2/3)^3 = Real.exp 1 * Real.exp 1 := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [← h2] at hu₂ hl₂ hh
  rw [c_exact (by norm_num : (499/1000 : ℝ) ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · ring_nf at hl₂ ⊢
    linarith only [hl₂]
  · ring_nf at hu₂ ⊢
    linarith only [hu₂]
  · by_contra! hle
    have hpow : Real.exp (2/3)^3 ≤ (1946/1000 : ℝ)^3 := by gcongr
    rw [hh] at hpow
    linarith only [hpow, hl₂]

theorem margin : (1/3 : ℝ) < 1 - Real.log (c (499/1000)) := by
  obtain ⟨hp, hu, he⟩ := numerical_certificate
  have h := (Real.log_lt_iff_lt_exp hp).mpr (hu.trans he)
  linarith

end
end AffineMoment

-- from e12/library/l01
namespace ShiftCauchy

open Filter Metric
open scoped Topology

noncomputable section

def affine (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z + a * deriv f z

def mixed (a : ℂ) (F : ℂ × ℂ → ℂ) (z w : ℂ) : ℂ :=
  affine a (fun x => affine a (fun y => F (x, y)) w) z

theorem affine_bound (a : ℂ) {f : ℂ → ℂ} {z : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, AnalyticAt ℂ f x)
    (hb : ∀ x ∈ closedBall z r, ‖f x‖ ≤ D) :
    ‖affine a f z‖ ≤ D * (1 + ‖a‖ / r) := by
  have hcl : closure (ball z r) ⊆ closedBall z r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hd : DiffContOnCl ℂ f (ball z r) :=
    ⟨fun x hx => (hh x (ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt,
      fun x hx => (hh x (hcl hx)).continuousAt.continuousWithinAt⟩
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun x hx => hb x (mem_closedBall.mpr (mem_sphere.mp hx).le))
  calc
    ‖affine a f z‖ ≤ ‖f z‖ + ‖a * deriv f z‖ := norm_add_le _ _
    _ = ‖f z‖ + ‖a‖ * ‖deriv f z‖ := by rw [norm_mul]
    _ ≤ D + ‖a‖ * (D / r) := add_le_add (hb z (mem_closedBall_self hr.le))
      (mul_le_mul_of_nonneg_left hder (norm_nonneg _))
    _ = _ := by ring

private theorem partial_value {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    deriv (fun y => F (x, y)) w = fderiv ℂ F (x, w) (0, 1) := by
  have hp : HasDerivAt (fun y : ℂ => (x, y)) ((0, 1) : ℂ × ℂ) w :=
    (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w hp).deriv

theorem analytic_partial {F : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ F (z, w)) :
    AnalyticAt ℂ (fun x => deriv (fun y => F (x, y)) w) z := by
  have hi : AnalyticAt ℂ (fun x : ℂ => (x, w)) z := by fun_prop
  have hd : AnalyticAt ℂ (fderiv ℂ F ∘ (fun x : ℂ => (x, w))) z := by
    apply AnalyticAt.comp
    · exact h.fderiv
    · exact hi
  let L : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)
  have hv : AnalyticAt ℂ (L ∘ (fderiv ℂ F ∘ (fun x : ℂ => (x, w)))) z := by
    apply AnalyticAt.comp
    · exact L.analyticAt _
    · exact hd
  apply hv.congr
  have he : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ F (x, w) :=
    hi.continuousAt.tendsto.eventually h.eventually_analyticAt
  filter_upwards [he] with x hx
  exact (partial_value hx).symm

private theorem analytic_slice {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    AnalyticAt ℂ (fun y => F (x, y)) w := by
  change AnalyticAt ℂ (F ∘ (fun y : ℂ => (x, y))) w
  apply AnalyticAt.comp
  · exact h
  · fun_prop

private theorem analytic_affine_slice (a : ℂ) {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    AnalyticAt ℂ (fun t => affine a (fun y => F (t, y)) w) x := by
  have hi : AnalyticAt ℂ (fun t : ℂ => (t, w)) x := by fun_prop
  have hv : AnalyticAt ℂ (F ∘ (fun t : ℂ => (t, w))) x := by
    apply AnalyticAt.comp
    · exact h
    · exact hi
  have hc : AnalyticAt ℂ (fun _ : ℂ => a) x := analyticAt_const
  exact hv.add (hc.mul (analytic_partial h))

theorem mixed_bound (a : ℂ) {F : ℂ × ℂ → ℂ} {z w : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, AnalyticAt ℂ F (x, y))
    (hb : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, ‖F (x, y)‖ ≤ D) :
    ‖mixed a F z w‖ ≤ D * (1 + ‖a‖ / r)^2 := by
  let G := fun x => affine a (fun y => F (x, y)) w
  have hg (x : ℂ) (hx : x ∈ closedBall z r) : AnalyticAt ℂ G x :=
    analytic_affine_slice a (hh x hx w (mem_closedBall_self hr.le))
  have hG (x : ℂ) (hx : x ∈ closedBall z r) :
      ‖G x‖ ≤ D * (1 + ‖a‖ / r) :=
    affine_bound a hr (fun y hy => analytic_slice (hh x hx y hy)) (hb x hx)
  calc
    ‖mixed a F z w‖ ≤ (D * (1 + ‖a‖ / r)) * (1 + ‖a‖ / r) := affine_bound a hr hg hG
    _ = _ := by ring

theorem mixed_tendsto_zero {ι : Type*} {l : Filter ι} (a z w : ℂ) {r : ℝ}
    (hr : 0 < r) (E : ι → ℂ × ℂ → ℂ) (δ : ι → ℝ)
    (hδ : Tendsto δ l (𝓝 0))
    (hh : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      AnalyticAt ℂ (E i) (x, y))
    (hb : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      ‖E i (x, y)‖ ≤ δ i) :
    Tendsto (fun i => mixed a (E i) z w) l (𝓝 0) := by
  have hd : Tendsto (fun i => δ i * (1 + ‖a‖ / r)^2) l (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const ((1 + ‖a‖ / r)^2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh, hb, (tendsto_order.mp hd).2 ε hε] with i hi bi hεi
  simpa only [dist_zero_right] using (mixed_bound a hr hi bi).trans_lt hεi

end
end ShiftCauchy

-- from e12/library/l02
namespace TwoRealSamples

noncomputable section

def K (a u : ℝ) : ℝ := a / (a^2 + u^2)

theorem sample_difference (u : ℝ) :
    (10 / 3) * (K 1 u - K 2 u / 2) =
      10 / ((1 + u^2) * (4 + u^2)) := by
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num [K] <;> field_simp [h₁.ne', h₄.ne'] <;> ring

theorem unit_majorant (u : ℝ) :
    (if 0 ≤ u ∧ u ≤ 1 then (1 : ℝ) else 0) ≤
      (10 / 3) * (K 1 u - K 2 u / 2) := by
  rw [sample_difference]
  split_ifs with hu
  · have hs : u^2 ≤ 1 := by
      nlinarith only [hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    have hb := mul_le_mul
      (show 1 + u^2 ≤ 2 by linarith)
      (show 4 + u^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply (le_div_iff₀ (by positivity : 0 < (1 + u^2) * (4 + u^2))).mpr
    linarith only [hb]
  · positivity

theorem multiset_majorant (Z : Multiset ℝ) :
    ((Z.filter (fun u => 0 ≤ u ∧ u ≤ 1)).card : ℝ) ≤
      (10 / 3) * ((Z.map (K 1)).sum - (Z.map (K 2)).sum / 2) := by
  classical
  refine Multiset.induction_on Z (by simp) ?_
  intro u s ih
  have hp := unit_majorant u
  by_cases hu : 0 ≤ u ∧ u ≤ 1
  · simp [hu] at hp ⊢
    linarith only [hp, ih]
  · simp [hu] at hp ⊢
    linarith only [hp, ih]

end

theorem kernel_displacement {x b : ℝ} (y : ℝ) (hx : 1 ≤ x)
    (hb : |b - x| ≤ 1 / 2) :
    |b / (b^2 + y^2) - x / (x^2 + y^2)| ≤ 1 / (x^2 + y^2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := by linarith
  have hX : 0 < x^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg y)
  have hB : 0 < b^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb₀) (sq_nonneg y)
  have hxb : x * b ≤ 2 * b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show x ≤ 2*b by linarith) hb₀.le]
  have hw : |y^2 - x*b| ≤ 2*(b^2 + y^2) := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg b, sq_nonneg y, mul_nonneg hx₀.le hb₀.le]
  have hid : b / (b^2 + y^2) - x / (x^2 + y^2) =
      (b-x)*(y^2-x*b) / ((b^2+y^2)*(x^2+y^2)) := by
    field_simp [hB.ne', hX.ne'] <;> ring
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hB hX)]
  apply (div_le_iff₀ (mul_pos hB hX)).mpr
  calc
    _ ≤ (1/2 : ℝ)*(2*(b^2+y^2)) := mul_le_mul hb hw (abs_nonneg _) (by norm_num)
    _ = _ := by field_simp [hX.ne'] <;> ring

theorem conjugate_pair_re (s : ℝ) (ρ : ℂ) :
    (((s : ℂ) - ρ)⁻¹ + ((s : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re =
      2 * ((s - ρ.re) / ((s - ρ.re)^2 + ρ.im^2)) := by
  simp [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    pow_two, two_mul, div_eq_mul_inv] <;> ring

theorem paired_displacement {a T : ℝ} (ha : 1 ≤ a) (hT : 1 ≤ T) (ρ : ℂ)
    (hβ₀ : 0 ≤ ρ.re) (hβ₁ : ρ.re ≤ 1) :
    |((((1/2 + a*T : ℝ) : ℂ) - ρ)⁻¹ +
       (((1/2 + a*T : ℝ) : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re -
       (2/T) * (a / (a^2 + (ρ.im/T)^2))| ≤
      (1/(a*T)) * ((2/T) * (a / (a^2 + (ρ.im/T)^2))) := by
  have hx : 1 ≤ a*T := by
    simpa using mul_le_mul ha hT (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ a)
  have ht₀ : 0 < T := by linarith
  have hx₀ : 0 < a*T := by linarith
  have hq : 0 < (a*T)^2 + ρ.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg _)
  have hscale : a^2 + (ρ.im/T)^2 = ((a*T)^2 + ρ.im^2)/T^2 := by
    field_simp [ht₀.ne'] <;> ring
  have hs : (2/T) * (a / (a^2 + (ρ.im/T)^2)) =
      2 * (a*T / ((a*T)^2 + ρ.im^2)) := by
    rw [hscale]
    field_simp [ht₀.ne', hq.ne'] <;> ring
  have hd := kernel_displacement (b := 1/2 + a*T - ρ.re) ρ.im hx
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [conjugate_pair_re, hs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2*(1 / ((a*T)^2 + ρ.im^2)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by field_simp [hx₀.ne', hq.ne'] <;> ring

end TwoRealSamples

-- from e12/library/l03
namespace TwoSampleCount

open Filter Topology

noncomputable section

def weight : ℂ → ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ 0 < ρ.im}.indicator zetaZeroOrder

def sample (a T : ℝ) (ρ : ℂ) : ℝ :=
  (weight ρ : ℝ) * (a / (a^2 + (ρ.im / T)^2))

private theorem diff_eq (T : ℝ) (ρ : ℂ) :
    (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ) =
      (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
  unfold sample
  generalize ρ.im / T = u
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num <;> field_simp [h₁.ne', h₄.ne'] <;> ring

private theorem finsum_nat_le_of_hasSum {ι : Type*} (f : ι → ℕ) {g : ι → ℝ}
    {a : ℝ} (hg : HasSum g a) (hle : ∀ i, (f i : ℝ) ≤ g i) :
    ((finsum f : ℕ) : ℝ) ≤ a := by
  classical
  have hn (i : ι) : 0 ≤ g i := (Nat.cast_nonneg (f i)).trans (hle i)
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp), Nat.cast_sum,
      ← hg.tsum_eq]
    exact (Finset.sum_le_sum (fun i _ => hle i)).trans
      (hg.summable.sum_le_tsum _ (fun i _ => hn i))
  · rw [finsum_of_not_hasFiniteSupport hf, Nat.cast_zero, ← hg.tsum_eq]
    exact tsum_nonneg hn

theorem count_le {T A B : ℝ} (hT : 0 < T)
    (h₁ : HasSum (sample 1 T) A) (h₂ : HasSum (sample 2 T) B) :
    (zeroCount T : ℝ) ≤ (10/3) * (A - (1/2) * B) := by
  classical
  have hs : HasSum (fun ρ => (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ))
      ((10/3) * (A - (1/2) * B)) := (h₁.sub (h₂.mul_left _)).mul_left _
  rw [zeroCount, finsum_mem_def]
  apply finsum_nat_le_of_hasSum ((nontrivialZerosUpTo T).indicator zetaZeroOrder) hs
  intro ρ
  rw [diff_eq]
  by_cases hz : ρ ∈ nontrivialZerosUpTo T
  · have hm : ρ ∈ {z : ℂ | IsNontrivialZero z ∧ 0 < z.im} := ⟨hz.1, hz.2.1⟩
    have hw : weight ρ = zetaZeroOrder ρ := Set.indicator_of_mem hm _
    rw [Set.indicator_of_mem hz, hw]
    have hu : 0 ≤ ρ.im / T := div_nonneg hz.2.1.le hT.le
    have hv : ρ.im / T ≤ 1 := (div_le_one hT).mpr hz.2.2
    have hsq : (ρ.im / T)^2 ≤ 1 := by
      nlinarith only [hv, mul_nonneg hu (sub_nonneg.mpr hv)]
    have hb := mul_le_mul
      (show 1 + (ρ.im/T)^2 ≤ 2 by linarith)
      (show 4 + (ρ.im/T)^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < (1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))).mpr
    linarith only [hb]
  · have hn : 0 ≤ (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
      positivity
    simpa [Set.indicator, hz] using hn

theorem denominator_of_sample_limits (A B : ℝ → ℝ)
    (h₁ : ∀ᶠ T in atTop, HasSum (sample 1 T) (A T))
    (h₂ : ∀ᶠ T in atTop, HasSum (sample 2 T) (B T))
    (hA : Tendsto (fun T => A T / (T * Real.log T)) atTop (𝓝 (1/4)))
    (hB : Tendsto (fun T => B T / (T * Real.log T)) atTop (𝓝 (1/4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (zeroCount T : ℝ) ≤ (5/12 + ε) * (T * Real.log T) := by
  have hlim : Tendsto
      (fun T => (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))))
      atTop (𝓝 ((10/3) * (1/4 - (1/2) * (1/4)) : ℝ)) :=
    (hA.sub (hB.const_mul _)).const_mul _
  have hev := hlim.eventually (gt_mem_nhds
    (show (10/3 : ℝ) * (1/4 - (1/2) * (1/4)) < 5/12 + ε by linarith))
  filter_upwards [h₁, h₂, hev, eventually_gt_atTop (1 : ℝ)] with T ha hb he hT
  have ht : 0 < T := by linarith
  have hq : 0 < T * Real.log T := mul_pos ht (Real.log_pos hT)
  change (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))) <
    5/12 + ε at he
  have hdiv : ((10/3) * (A T - (1/2) * B T)) / (T * Real.log T) < 5/12 + ε := by
    calc
      _ = _ := by ring
      _ < _ := he
  exact (count_le ht ha hb).trans ((div_lt_iff₀ hq).mp hdiv).le

theorem sum_displacement {ι : Type*} {p q : ι → ℝ} {P c : ℝ}
    (hp : HasSum p P) (hq : ∀ i, 0 ≤ q i) (hc : c ≤ 1/2)
    (hd : ∀ i, |p i - q i| ≤ c * q i) :
    ∃ Q : ℝ, HasSum q Q ∧ |P - Q| ≤ c * Q := by
  classical
  have hdom (i : ι) : q i ≤ 2 * p i := by
    linarith only [(abs_le.mp (hd i)).1, mul_le_mul_of_nonneg_right hc (hq i)]
  have hmaj : Summable (fun i => 2 * p i) := (hp.mul_left (2 : ℝ)).summable
  have hs : Summable q := Summable.of_nonneg_of_le hq hdom hmaj
  let Q : ℝ := ∑' i, q i
  have hQ : HasSum q Q := hs.hasSum
  have he : HasSum (fun i => p i - q i) (P - Q) := hp.sub hQ
  have hu : HasSum (fun i => c * q i) (c * Q) := hQ.mul_left c
  have hl : HasSum (fun i => -(c * q i)) (-(c * Q)) := hu.neg
  have mono {f g : ι → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y)
      (hle : ∀ i, f i ≤ g i) : x ≤ y := hasSum_le hle hf hg
  exact ⟨Q, hQ, abs_le.mpr ⟨mono hl he (fun i => (abs_le.mp (hd i)).1),
    mono he hu (fun i => (abs_le.mp (hd i)).2)⟩⟩

end
end TwoSampleCount

-- from e13/library/l00
namespace LocalDiagonal

noncomputable def residual (X Y Z : ℂ) : ℂ :=
  (1 - X - Y + Z) * (1 - Z) / ((1 - X) * (1 - Y))

theorem residual_sub_one {X Y Z : ℂ} (hX : 1 - X ≠ 0) (hY : 1 - Y ≠ 0) :
    residual X Y Z - 1 = -((Z - X) * (Z - Y)) / ((1 - X) * (1 - Y)) := by
  unfold residual
  field_simp [hX, hY] <;> ring

end LocalDiagonal

-- from e14/library/l00
namespace PhaseProbe

open Set

private theorem odd_count_bound {T : ℝ} (hN : 0 < zeroCount T) (J : Finset ℂ)
    (hmem : ∀ z ∈ J, z ∈ nontrivialZerosUpTo T ∧ z.re = 1/2)
    (hodd : ∀ z ∈ J, ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta z = (m : ℕ∞)) :
    3 * J.card ≤ zeroCount T + 2 * simpleCriticalZeroCount T := by
  classical
  let f : ℂ → ℕ := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hc : zeroCount T = ∑ᶠ z, f z := by simp only [zeroCount, finsum_mem_def, f]
  have hf : (Function.support f).Finite := by
    by_contra hi
    exact (ne_of_gt hN) (hc.trans (finsum_of_not_hasFiniteSupport hi))
  let S : Set ℂ := {z : ℂ | IsNontrivialZero z ∧ z.re = 1/2 ∧
    0 < z.im ∧ z.im ≤ T ∧ analyticOrderAt riemannZeta z = 1}
  have hS : S.Finite := hf.subset (by
    rintro z ⟨hz, _, hp, ht, ho⟩
    have hzt : z ∈ nontrivialZerosUpTo T := ⟨hz, hp, ht⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder z ≠ 0
    rw [Set.indicator_of_mem hzt]
    simp [zetaZeroOrder, ho])
  have hpoint (z : ℂ) (hj : z ∈ J) : 3 ≤ f z + (if z ∈ S then 2 else 0) := by
    obtain ⟨hz, hre⟩ := hmem z hj
    obtain ⟨m, ⟨k, hk⟩, he⟩ := hodd z hj
    have hfz : f z = m := by
      change (nontrivialZerosUpTo T).indicator zetaZeroOrder z = m
      rw [Set.indicator_of_mem hz, zetaZeroOrder, he, ENat.toNat_natCast]
    rw [hfz]
    by_cases h : m = 1
    · have hs : z ∈ S := ⟨hz.1, hre, hz.2.1, hz.2.2, by simpa [h] using he⟩
      norm_num [hs, h]
    · have h3 : 3 ≤ m := by omega
      split_ifs <;> omega
  have hw : (∑ z ∈ J, f z) ≤ zeroCount T := by
    rw [hc, finsum_eq_sum_of_support_subset f (s := J ∪ hf.toFinset) (by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr (hf.mem_toFinset.mpr hz)))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    · intro z _ _
      exact Nat.zero_le _
  have hs : (J.filter (fun z => z ∈ S)).card ≤ simpleCriticalZeroCount T := by
    change _ ≤ S.ncard
    rw [ncard_eq_toFinset_card S hS]
    apply Finset.card_le_card
    intro z hz
    exact hS.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hb : (∑ z ∈ J, if z ∈ S then (2 : ℕ) else 0) =
      2 * (J.filter (fun z => z ∈ S)).card := by
    calc
      _ = ∑ z ∈ J.filter (fun z => z ∈ S), (2 : ℕ) := by rw [Finset.sum_filter]
      _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]
  calc
    3 * J.card = ∑ z ∈ J, (3 : ℕ) := by simp [nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ z ∈ J, (f z + (if z ∈ S then 2 else 0)) := Finset.sum_le_sum hpoint
    _ = (∑ z ∈ J, f z) + 2 * (J.filter (fun z => z ∈ S)).card := by
      rw [Finset.sum_add_distrib, hb]
    _ ≤ _ := add_le_add hw (Nat.mul_le_mul_left 2 hs)

theorem finite_height_bound {T I : ℝ} (hN : 0 < zeroCount T)
    (J : Finset ℕ) (ρ : ℕ → ℂ) (hinj : Function.Injective ρ)
    (hi : |I| ≤ 2 * (J.card : ℝ))
    (hmem : ∀ j ∈ J, ρ j ∈ nontrivialZerosUpTo T ∧ (ρ j).re = 1/2)
    (hodd : ∀ j ∈ J, ∃ m : ℕ, Odd m ∧ analyticOrderAt riemannZeta (ρ j) = (m : ℕ∞)) :
    3 * |I| - 2 * (zeroCount T : ℝ) ≤ 4 * (simpleCriticalZeroCount T : ℝ) := by
  classical
  have hc := odd_count_bound hN (J.image ρ)
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hmem j hj)
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hodd j hj)
  rw [Finset.card_image_of_injective _ hinj] at hc
  have hr : 3 * (J.card : ℝ) ≤ (zeroCount T : ℝ) + 2 * (simpleCriticalZeroCount T : ℝ) := by
    exact_mod_cast hc
  linarith

end PhaseProbe

-- from e17/library/l00
namespace MollifierIncidence

noncomputable section

def box (H : ℕ) := Finset.Icc 1 H

theorem interval_sum {R : Type*} [AddCommMonoid R] {H d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hnH : n ≤ H) (f : ℕ → ℕ → R) :
    (∑ k ∈ box H, if d ∣ k ∧ k ∣ n then f (k/d) (n/k) else 0) =
      if d ∣ n then ∑ j ∈ (n/d).divisors, f j ((n/d)/j) else 0 := by
  classical
  by_cases hdn : d ∣ n
  · rw [if_pos hdn]
    obtain ⟨q, rfl⟩ := hdn
    have hq : q ≠ 0 := by
      intro h
      simp [h] at hn
    have he : (box H).filter (fun k => d ∣ k ∧ k ∣ d*q) =
        q.divisors.image (fun j => d*j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, ⟨l, hl⟩⟩
        refine ⟨j, ⟨⟨l, ?_⟩, hq⟩, rfl⟩
        exact mul_left_cancel₀ hd.ne' (by simpa only [Nat.mul_assoc] using hl)
      · rintro ⟨j, ⟨hj, _⟩, rfl⟩
        have hjp : 0 < j := by
          by_contra! h
          have he : j = 0 := by omega
          simp [he, hq] at hj
        have hk : d*j ∣ d*q := mul_dvd_mul_left d hj
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hjp, (Nat.le_of_dvd hn hk).trans hnH⟩,
          ⟨j, rfl⟩, hk⟩
    rw [← Finset.sum_filter, he, Finset.sum_image]
    · simp only [Nat.mul_div_cancel_left _ hd, Nat.mul_div_mul_left _ _ hd]
    · intro a _ b _ hab
      exact mul_left_cancel₀ hd.ne' hab
  · rw [if_neg hdn]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun h => hdn (dvd_trans h.1 h.2))

theorem divisor_delta {R : Type*} [Zero R] [One R] {d n : ℕ} (hd : 0 < d) :
    (if d ∣ n then (if n/d = 1 then (1 : R) else 0) else 0) =
      if n = d then 1 else 0 := by
  by_cases he : n = d
  · subst n
    simp [Nat.div_self hd]
  · rw [if_neg he]
    by_cases hv : d ∣ n
    · have hquot : n/d ≠ 1 := by
        intro h
        apply he
        calc
          n = n/d*d := (Nat.div_mul_cancel hv).symm
          _ = d := by rw [h, one_mul]
      rw [if_pos hv, if_neg hquot]
    · rw [if_neg hv]

theorem mu_sum (n : ℕ) :
    (∑ j ∈ n.divisors, ArithmeticFunction.moebius j) =
      if n = 1 then (1 : ℤ) else 0 := by
  let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  have hz : ArithmeticFunction.moebius * Z = 1 := ArithmeticFunction.moebius_mul_coe_zeta
  have h := congrArg (fun a : ArithmeticFunction ℤ => a n) hz
  change (ArithmeticFunction.moebius * Z) n = (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => ArithmeticFunction.moebius i * Z j)] at h
  calc
    _ = ∑ j ∈ n.divisors, ArithmeticFunction.moebius j * Z (n/j) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hjn, hn⟩ := Nat.mem_divisors.mp hj
      have hq : n/j ≠ 0 := by
        intro he
        have hm := Nat.div_mul_cancel hjn
        rw [he, zero_mul] at hm
        exact hn hm.symm
      change _ = _ * ((ArithmeticFunction.zeta (n/j) : ℕ) : ℤ)
      simp [ArithmeticFunction.zeta, hq]
    _ = (1 : ArithmeticFunction ℤ) n := h
    _ = _ := by simp [ArithmeticFunction.one_apply]

theorem mu_sum_complement (n : ℕ) :
    (∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j)) =
      if n = 1 then (1 : ℤ) else 0 := by
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.2 :=
      (Nat.sum_divisorsAntidiagonal (fun _ j => ArithmeticFunction.moebius j)).symm
    _ = _ := (Nat.sum_divisorsAntidiagonal'
      (fun _ j => ArithmeticFunction.moebius j)).trans (mu_sum n)

def mu (j : ℕ) : ℝ := ArithmeticFunction.moebius j

def entry (b : ℕ → ℝ) (d n : ℕ) : ℝ := if d ∣ n then b (n/d) else 0

def act (H : ℕ) (b x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ box H, entry b d n * x n

theorem inverse_act {H d : ℕ} (hd : d ∈ box H) (b c x : ℕ → ℝ)
    (hbc : ∀ q : ℕ, (∑ j ∈ q.divisors, b j * c (q/j)) =
      if q = 1 then 1 else 0) :
    act H b (act H c x) d = x d := by
  classical
  have hdp : 0 < d := (Finset.mem_Icc.mp hd).1
  have hrow (n : ℕ) (hn : n ∈ box H) :
      (∑ k ∈ box H, entry b d k * entry c k n) = if n = d then 1 else 0 := by
    obtain ⟨hnp, hnH⟩ := Finset.mem_Icc.mp hn
    calc
      _ = ∑ k ∈ box H, if d ∣ k ∧ k ∣ n then b (k/d) * c (n/k) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h₁ : d ∣ k <;> by_cases h₂ : k ∣ n <;> simp [entry, h₁, h₂]
      _ = _ := by
        rw [interval_sum hdp hnp hnH (fun i j => b i * c j), hbc]
        exact divisor_delta hdp
  unfold act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ n ∈ box H, (if n = d then (1 : ℝ) else 0) * x n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hrow n hn]
    _ = _ := by simp [ite_mul, hd]

theorem mobius_after_upper {H d : ℕ} (hd : d ∈ box H) (x : ℕ → ℝ) :
    act H mu (act H (fun _ => 1) x) d = x d := by
  apply inverse_act hd
  intro q
  simp only [mul_one, mu]
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 1 by
      simpa [h] using mu_sum q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 0 by
      simpa [h] using mu_sum q)

theorem upper_after_mobius {H d : ℕ} (hd : d ∈ box H) (x : ℕ → ℝ) :
    act H (fun _ => 1) (act H mu x) d = x d := by
  apply inverse_act hd
  intro q
  simp only [one_mul, mu]
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius (q/j)) = 1 by
      simpa [h] using mu_sum_complement q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius (q/j)) = 0 by
      simpa [h] using mu_sum_complement q)

def phi (n : ℕ) : ℝ := n.totient

def G (H : ℕ) : ℝ := ∑ d ∈ box H, (mu d)^2 / phi d

def optY (H d : ℕ) : ℝ := mu d / phi d / G H

def witness (H n : ℕ) : ℝ := (n : ℝ) * act H mu (optY H) n

def coord (H : ℕ) (x : ℕ → ℝ) := act H (fun _ => 1) (fun n => x n / (n : ℝ))

def objective (H : ℕ) (y : ℕ → ℝ) : ℝ := ∑ d ∈ box H, phi d * (y d)^2

theorem phi_pos {H d : ℕ} (hd : d ∈ box H) : 0 < phi d := by
  have hp : 0 < d := (Finset.mem_Icc.mp hd).1
  have ht : 0 < d.totient := Nat.totient_pos.mpr hp
  unfold phi
  exact_mod_cast ht

theorem G_pos {H : ℕ} (hH : 1 ≤ H) : 0 < G H := by
  have h1 : 1 ∈ box H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  apply Finset.sum_pos' (fun d hd => div_nonneg (sq_nonneg _) (phi_pos hd).le)
  exact ⟨1, h1, by norm_num [mu, phi]⟩

theorem act_one (H : ℕ) (b y : ℕ → ℝ) :
    act H b y 1 = ∑ d ∈ box H, b d * y d := by simp [act, entry]

theorem normal_coord {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) :
    (∑ d ∈ box H, mu d * coord H x d) = x 1 := by
  have h1 : 1 ∈ box H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  have h := mobius_after_upper h1 (fun n => x n / (n : ℝ))
  rw [act_one] at h
  simpa only [coord, Nat.cast_one, div_one] using h

theorem normal_optY {H : ℕ} (hH : 1 ≤ H) :
    (∑ d ∈ box H, mu d * optY H d) = 1 := by
  calc
    _ = (∑ d ∈ box H, (mu d)^2 / phi d) / G H := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      unfold optY
      ring
    _ = 1 := div_self (G_pos hH).ne'

theorem completion {H : ℕ} (hH : 1 ≤ H) (y : ℕ → ℝ)
    (hy : (∑ d ∈ box H, mu d * y d) = 1) :
    objective H y - 1/G H = ∑ d ∈ box H, phi d * (y d - optY H d)^2 := by
  have hg := (G_pos hH).ne'
  symm
  calc
    _ = ∑ d ∈ box H, (phi d*(y d)^2 - 2*(mu d*y d)/G H +
          ((mu d)^2 / phi d)/(G H)^2) := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold optY
      field_simp [(phi_pos hd).ne', hg] <;> ring
    _ = objective H y - 2*1/G H + G H/(G H)^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, hy] <;> rfl
    _ = _ := by field_simp [hg] <;> ring

theorem witness_coord {H d : ℕ} (hd : d ∈ box H) : coord H (witness H) d = optY H d := by
  calc
    _ = act H (fun _ => 1) (act H mu (optY H)) d := by
      change (∑ n ∈ box H, entry (fun _ => 1) d n * (witness H n / (n : ℝ))) =
        ∑ n ∈ box H, entry (fun _ => 1) d n * act H mu (optY H) n
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      exact congrArg (entry (fun _ => 1) d n * ·)
        ((div_eq_iff hne).mpr (mul_comm (n : ℝ) (act H mu (optY H) n)))
    _ = _ := upper_after_mobius hd _

theorem exact_minimum {H : ℕ} (hH : 1 ≤ H) :
    witness H 1 = 1 ∧ objective H (coord H (witness H)) = 1/G H ∧
      ∀ x : ℕ → ℝ, x 1 = 1 → 1/G H ≤ objective H (coord H x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witness, Nat.cast_one, one_mul, act_one, normal_optY hH]
  · calc
      _ = objective H (optY H) :=
        Finset.sum_congr rfl (fun d hd => by rw [witness_coord hd])
      _ = _ := sub_eq_zero.mp (by simpa using completion hH (optY H) (normal_optY hH))
  · intro x hx
    apply sub_nonneg.mp
    rw [completion hH _ ((normal_coord hH x).trans hx)]
    exact Finset.sum_nonneg (fun d hd => mul_nonneg (phi_pos hd).le (sq_nonneg _))

def upper {R : Type*} [AddCommMonoid R] (H : ℕ) (a : ℕ → R) (d : ℕ) : R :=
  ∑ h ∈ box H, if d ∣ h then a h else 0

theorem divisor_row {R : Type*} [AddCommMonoid R] {n H : ℕ}
    (hn : 0 < n) (hnH : n ≤ H) (f : ℕ → R) :
    (∑ d ∈ box H, if d ∣ n then f d else 0) = ∑ d ∈ n.divisors, f d := by
  have he : (box H).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, box, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, hn.ne'⟩
    · rintro ⟨hd, _⟩
      have hp : 0 < d := by
        by_contra! hh
        obtain rfl : d = 0 := by omega
        simpa [hn.ne'] using hd
      exact ⟨⟨hp, (Nat.le_of_dvd hn hd).trans hnH⟩, hd⟩
  rw [← Finset.sum_filter, he]

theorem diagonalize {R : Type*} [CommRing R] (H : ℕ) (J a b : ℕ → R) :
    (∑ h ∈ box H, ∑ k ∈ box H,
      (∑ d ∈ (Nat.gcd h k).divisors, J d) * a h * b k) =
    ∑ d ∈ box H, J d * upper H a d * upper H b d := by
  classical
  symm
  calc
    _ = ∑ d ∈ box H, ∑ h ∈ box H, ∑ k ∈ box H,
        if d ∣ Nat.gcd h k then J d * a h * b k else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      calc
        _ = upper H a d * (J d * upper H b d) := by ring
        _ = _ := by
          unfold upper
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          by_cases h₁ : d ∣ h <;> by_cases h₂ : d ∣ k <;>
            simp [Nat.dvd_gcd_iff, h₁, h₂, mul_left_comm, mul_assoc]
    _ = ∑ h ∈ box H, ∑ k ∈ box H, ∑ d ∈ box H,
        if d ∣ Nat.gcd h k then J d * a h * b k else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro k _
      have hh' : 1 ≤ h ∧ h ≤ H := Finset.mem_Icc.mp hh
      have hd := Nat.gcd_dvd_left h k
      have hp : 0 < Nat.gcd h k := by
        by_contra! hle
        have he : Nat.gcd h k = 0 := by omega
        rw [he, zero_dvd_iff] at hd
        omega
      rw [divisor_row hp ((Nat.le_of_dvd hh'.1 hd).trans hh'.2)]
      simp only [Finset.sum_mul]

def gcdForm (H : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ h ∈ box H, ∑ k ∈ box H, (Nat.gcd h k : ℝ) * (x h / h) * (x k / k)

theorem gcdForm_eq (H : ℕ) (x : ℕ → ℝ) :
    gcdForm H x = objective H (coord H x) := by
  have ht (n : ℕ) : (∑ d ∈ n.divisors, phi d) = (n : ℝ) := by
    unfold phi
    exact_mod_cast Nat.sum_totient n
  have hu (d : ℕ) : upper H (fun n => x n / (n : ℝ)) d = coord H x d := by
    unfold upper coord act
    apply Finset.sum_congr rfl
    intro n _
    by_cases hd : d ∣ n <;> simp [entry, hd]
  simpa only [ht, hu, gcdForm, objective, pow_two, mul_assoc] using
    diagonalize H phi (fun n => x n / (n : ℝ)) (fun n => x n / (n : ℝ))

theorem gcdForm_minimum {H : ℕ} (hH : 1 ≤ H) :
    witness H 1 = 1 ∧ gcdForm H (witness H) = 1/G H ∧
      ∀ x : ℕ → ℝ, x 1 = 1 → 1/G H ≤ gcdForm H x := by
  simpa only [gcdForm_eq] using exact_minimum hH

theorem witness_pairing {H : ℕ} (hH : 1 ≤ H) (z : ℕ → ℝ) :
    (∑ d ∈ box H, phi d * coord H (witness H) d * coord H z d) = z 1 / G H := by
  rw [← normal_coord hH z, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [witness_coord hd]
  unfold optY
  field_simp [(phi_pos hd).ne', (G_pos hH).ne'] <;> ring

theorem log_leg_vanishes {H : ℕ} (hH : 1 ≤ H) :
    (∑ d ∈ box H, phi d * coord H (witness H) d *
      coord H (fun k => witness H k * Real.log (k : ℝ)) d) = 0 := by
  rw [witness_pairing hH]
  simp

def muC (n : ℕ) : ℂ := ArithmeticFunction.moebius n

theorem muC_sum (q : ℕ) :
    (∑ j ∈ q.divisors, muC j) = if q = 1 then (1 : ℂ) else 0 := by
  unfold muC
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 1 by
      simpa [h] using mu_sum q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 0 by
      simpa [h] using mu_sum q)

def jordan (W : ℕ → ℂ) (d : ℕ) : ℂ := ∑ e ∈ d.divisors, W e * muC (d/e)

theorem jordan_sum {n : ℕ} (hn : 0 < n) (W : ℕ → ℂ) :
    (∑ d ∈ n.divisors, jordan W d) = W n := by
  classical
  calc
    _ = ∑ d ∈ box n, if d ∣ n then jordan W d else 0 :=
      (divisor_row hn (le_refl n) (jordan W)).symm
    _ = ∑ d ∈ box n, ∑ e ∈ box n,
        if e ∣ d ∧ d ∣ n then W e * muC (d/e) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : d ∣ n
      · simp only [h, if_true, and_true]
        exact (divisor_row (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
          (fun e => W e * muC (d/e))).symm
      · simp [h]
    _ = ∑ e ∈ box n, W e * (if n = e then (1 : ℂ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      have hp : 0 < e := (Finset.mem_Icc.mp he).1
      calc
        _ = W e * ∑ d ∈ box n, if e ∣ d ∧ d ∣ n then muC (d/e) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : e ∣ d ∧ d ∣ n <;> simp [h]
        _ = _ := by
          rw [interval_sum hp hn (le_refl n) (fun i _ => muC i), muC_sum, divisor_delta hp]
    _ = _ := by
      have hh : n ∈ box n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      simp [mul_ite, hh]

def shiftedLeg (x : ℕ → ℝ) (u : ℂ) (n : ℕ) : ℂ := (x n : ℂ) / (n : ℂ) ^ (1 + u)

theorem shifted_diagonal (H : ℕ) (x : ℕ → ℝ) (α β : ℂ) :
    (∑ h ∈ box H, ∑ k ∈ box H,
      (Nat.gcd h k : ℂ) ^ (1 + α + β) * shiftedLeg x β h * shiftedLeg x α k) =
    ∑ d ∈ box H, jordan (fun e => (e : ℂ) ^ (1 + α + β)) d *
      upper H (shiftedLeg x β) d * upper H (shiftedLeg x α) d := by
  let W := fun n : ℕ => (n : ℂ) ^ (1 + α + β)
  calc
    _ = ∑ h ∈ box H, ∑ k ∈ box H, (∑ d ∈ (Nat.gcd h k).divisors, jordan W d) *
          shiftedLeg x β h * shiftedLeg x α k := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro k _
      have hp : 0 < h := (Finset.mem_Icc.mp hh).1
      have hg : 0 < Nat.gcd h k := by
        by_contra! hle
        have he : Nat.gcd h k = 0 := by omega
        have hd := Nat.gcd_dvd_left h k
        rw [he, zero_dvd_iff] at hd
        omega
      rw [jordan_sum hg]
    _ = _ := diagonalize H (jordan W) (shiftedLeg x β) (shiftedLeg x α)

end
end MollifierIncidence

-- from e17/library/l01
namespace GaussianHeight

open Complex Set MeasureTheory

noncomputable section

private theorem adjacent_log {q r : ℕ} (hr : 0 < r) (hlt : r < q) :
    1 / ((r : ℝ) + 1) ≤ Real.log ((q : ℝ) / r) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : (r : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hp : 0 < (r : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hr' hp)
  rw [Real.log_div hr'.ne' hp.ne'] at h
  have he : (r : ℝ) / ((r : ℝ) + 1) - 1 = -(1 / ((r : ℝ) + 1)) := by
    field_simp [hp.ne'] <;> ring
  rw [he] at h
  rw [Real.log_div (hp.trans_le hs).ne' hr'.ne']
  linarith only [h, Real.log_le_log hp hs]

private theorem ordered_gap {q r : ℕ} {R : ℝ} (hr : 0 < r) (hlt : r < q)
    (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ Real.log ((q : ℝ) / r) := by
  have h1 : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hle : (r : ℝ) ≤ q := by exact_mod_cast hlt.le
  have hs := (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r : 0 ≤ (r : ℝ))).trans hprod
  have hrR : (r : ℝ) ≤ R := by
    by_contra! hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) (show 0 < (r : ℝ) + R by linarith)]
  exact (one_div_le_one_div_of_le (by linarith : 0 < (r : ℝ) + 1)
    (by linarith : (r : ℝ) + 1 ≤ 2 * R)).trans (adjacent_log hr hlt)

theorem integer_frequency_gap {q r : ℕ} {R : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hne : q ≠ r) (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ |Real.log ((q : ℝ) / r)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    calc
      _ ≤ Real.log ((r : ℝ) / q) := ordered_gap hq h hR (by simpa [mul_comm] using hprod)
      _ = -Real.log ((q : ℝ) / r) := by
        rw [Real.log_div hr'.ne' hq'.ne', Real.log_div hq'.ne' hr'.ne']
        ring
      _ ≤ _ := neg_le_abs _
  · exact (ordered_gap hr h hR hprod).trans (le_abs_self _)

def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

def window (u H ν : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((z - (u : ℂ)) * ((H⁻¹ : ℝ) : ℂ)) ^ 2) + z * I * (ν : ℂ))

theorem norm_window (u H ν x y : ℝ) :
    ‖window u H ν (point x y)‖ =
      Real.exp ((y/H)^2 - ((x-u)/H)^2 - y*ν) := by
  rw [window, Complex.norm_exp]
  congr 1
  simp only [div_eq_mul_inv]
  generalize H⁻¹ = j
  simp [point, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem sq_div_le {y H : ℝ} (hH : 0 < H) (hy : |y| ≤ H) :
    (y/H)^2 ≤ 1 := by
  have h : |y/H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH]
    exact (div_le_one hH).mpr hy
  nlinarith only [mul_self_le_mul_self (abs_nonneg (y/H)) h, sq_abs (y/H)]

private theorem edge_norm {f : ℝ → ℂ} {a b C : ℝ}
    (hf : ∀ x ∈ uIcc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hf x (uIoc_subset_uIcc hx)

theorem rectangle_shift (f : ℂ → ℂ) (a b d C : ℝ)
    (hhol : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc 0 d))
    (hl : ∀ y ∈ uIcc 0 d, ‖f (point a y)‖ ≤ C)
    (hr : ∀ y ∈ uIcc 0 d, ‖f (point b y)‖ ≤ C) :
    ‖∫ x in a..b, f (point x 0)‖ ≤
      ‖∫ x in a..b, f (point x d)‖ + 2*C*|d| := by
  let B := ∫ x in a..b, f (point x 0)
  let U := ∫ x in a..b, f (point x d)
  let L := ∫ y in (0 : ℝ)..d, f (point a y)
  let R := ∫ y in (0 : ℝ)..d, f (point b y)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (⟨a, 0⟩ : ℂ) (⟨b, d⟩ : ℂ) hhol
  change ((B - U) + I • R) - I • L = 0 at he
  have hid : B = (U - I • R) + I • L := by linear_combination he
  have hL : ‖L‖ ≤ C * |d| := by simpa [L] using edge_norm hl
  have hR : ‖R‖ ≤ C * |d| := by simpa [R] using edge_norm hr
  change ‖B‖ ≤ ‖U‖ + 2*C*|d|
  calc
    ‖B‖ = ‖(U - I • R) + I • L‖ := congrArg (fun z : ℂ => ‖z‖) hid
    _ ≤ ‖U - I • R‖ + ‖I • L‖ := norm_add_le _ _
    _ ≤ (‖U‖ + ‖I • R‖) + ‖I • L‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by
      simp only [norm_smul, Complex.norm_I, one_mul]
      linarith only [hL, hR]

private theorem gaussian_mass {a b u H : ℝ} (hab : a ≤ b) (hH : 0 < H) :
    (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) ≤ H * Real.pi := by
  let v := fun x : ℝ => (x-u)/H
  let g := fun x : ℝ => 1/(1+(v x)^2)
  have hden : Continuous (fun x : ℝ => 1+(v x)^2) := by dsimp [v]; fun_prop
  have hc : Continuous g := continuous_const.div hden
    (fun x => (show (0 : ℝ) < 1+(v x)^2 by positivity).ne')
  have he : Continuous (fun x : ℝ => Real.exp (-(v x)^2)) := by dsimp [v]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun t => H * Real.arctan (v t)) (g x) x := by
    have hv : HasDerivAt v (1/H) x := ((hasDerivAt_id x).sub_const u).div_const H
    convert ((Real.hasDerivAt_arctan (v x)).comp x hv).const_mul H using 1 <;>
      first | rfl | (dsimp only [g]; field_simp [hH.ne'] <;> ring)
  calc
    _ ≤ ∫ x in a..b, g x := by
      apply intervalIntegral.integral_mono_on hab (he.intervalIntegrable a b)
        (hc.intervalIntegrable a b)
      intro x _
      change Real.exp (-(v x)^2) ≤ 1/(1+(v x)^2)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp ((v x)^2)])
    _ = H * Real.arctan (v b) - H * Real.arctan (v a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)
    _ = H * (Real.arctan (v b) - Real.arctan (v a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [Real.arctan_lt_pi_div_two (v b), Real.neg_pi_div_two_lt_arctan (v a)]) hH.le

set_option maxHeartbeats 1200000 in
theorem gaussian_rectangle {a b u D H ν M : ℝ} (A : ℂ → ℂ)
    (hab : a ≤ b) (hH : 0 < H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ha : D ≤ |a-u|) (hb : D ≤ |b-u|)
    (hhol : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → DifferentiableAt ℂ A z)
    (hbd : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → ‖A z‖ ≤ M) :
    ‖∫ x in a..b, A (point x 0) * window u H ν (point x 0)‖ ≤
      M * Real.exp (1-H*|ν|) * (H*Real.pi) +
      2 * (M * Real.exp (1-(D/H)^2)) * H := by
  let d : ℝ := if 0 ≤ ν then H else -H
  have hd : |d| = H := by by_cases h : 0 ≤ ν <;> simp [d, h, abs_of_pos hH]
  have hphase : d*ν = H*|ν| := by
    by_cases h : 0 ≤ ν
    · simp [d, h, abs_of_nonneg h]
    · simp [d, h, abs_of_neg (lt_of_not_ge h)]
  have hyr {y : ℝ} (hy : y ∈ uIcc 0 d) : |y| ≤ H ∧ 0 ≤ y*ν := by
    by_cases h : 0 ≤ ν
    · rw [show d = H from if_pos h, uIcc_of_le hH.le] at hy
      exact ⟨by simpa only [abs_of_nonneg hy.1] using hy.2, mul_nonneg hy.1 h⟩
    · rw [show d = -H from if_neg h, uIcc_of_ge (neg_nonpos.mpr hH.le)] at hy
      exact ⟨by rw [abs_of_nonpos hy.2]; linarith only [hy.1],
        mul_nonneg_of_nonpos_of_nonpos hy.2 (le_of_not_ge h)⟩
  let f := fun z : ℂ => A z * window u H ν z
  have hf {z : ℂ} (hx : z.re ∈ uIcc a b) (hy : |z.im| ≤ H) :
      DifferentiableAt ℂ f z := by
    apply (hhol z hx hy).mul
    unfold window
    fun_prop
  have hpt {x y : ℝ} (hx : x ∈ uIcc a b) (hy : |y| ≤ H) :
      ‖f (point x y)‖ ≤ M * Real.exp (1 - ((x-u)/H)^2 - y*ν) := by
    dsimp only [f]
    rw [norm_mul, norm_window]
    apply mul_le_mul (hbd _ (by simpa [point] using hx) (by simpa [point] using hy))
      (Real.exp_le_exp.mpr (by linarith only [sq_div_le hH hy])) (Real.exp_pos _).le hM
  have hv {x : ℝ} (hx : x ∈ uIcc a b) (hDx : D ≤ |x-u|) (y : ℝ) (hy : y ∈ uIcc 0 d) :
      ‖f (point x y)‖ ≤ M * Real.exp (1-(D/H)^2) := by
    have hs : D/H ≤ |(x-u)/H| := by
      rw [abs_div, abs_of_pos hH]
      exact div_le_div_of_nonneg_right hDx hH.le
    apply (hpt hx (hyr hy).1).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    nlinarith only [(hyr hy).2, sq_abs ((x-u)/H),
      mul_self_le_mul_self (div_nonneg hD hH.le) hs]
  have hr := rectangle_shift f a b d (M * Real.exp (1-(D/H)^2))
    (fun z hz => (hf hz.1 (hyr hz.2).1).differentiableWithinAt)
    (hv left_mem_uIcc ha) (hv right_mem_uIcc hb)
  rw [hd] at hr
  refine hr.trans (add_le_add_left ?_ _)
  let P := M * Real.exp (1-H*|ν|)
  have hcpt : Continuous (fun t : ℝ => point t d) := by unfold point; fun_prop
  have hc : ContinuousOn (fun t : ℝ => f (point t d)) (uIcc a b) := by
    intro x hx
    have h := hf (z := point x d) (by simpa [point] using hx) (by simpa [point] using hd.le)
    have h₁ : ContinuousAt (fun t : ℝ => point t d) x := hcpt.continuousAt
    have h₂ : ContinuousAt (fun t : ℝ => f (point t d)) x :=
      Filter.Tendsto.comp h.continuousAt h₁
    exact h₂.continuousWithinAt
  have hg : Continuous (fun x : ℝ => Real.exp (-(((x-u)/H)^2))) := by fun_prop
  calc
    _ ≤ ∫ x in a..b, ‖f (point x d)‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, P * Real.exp (-(((x-u)/H)^2)) := by
      apply intervalIntegral.integral_mono_on hab hc.norm.intervalIntegrable
        ((continuous_const.mul hg).intervalIntegrable a b)
      intro x hx
      rw [← uIcc_of_le hab] at hx
      apply (hpt hx hd.le).trans
      have hs : 1 - ((x-u)/H)^2 - d*ν = (1-H*|ν|) + -(((x-u)/H)^2) := by
        rw [hphase]; ring
      rw [hs, Real.exp_add]
      exact le_of_eq (mul_assoc _ _ _).symm
    _ = P * (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_mass hab hH) (mul_nonneg hM (Real.exp_pos _).le)

theorem dyadic_off_diagonal {T H M R u : ℝ} {q r : ℕ}
    (A : ℂ → ℂ) (hT : 0 < T) (hH : 0 < H) (hM : 0 ≤ M) (hu : u ∈ Icc T (2*T))
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) (hR : 0 ≤ R) (hprod : (q : ℝ)*r ≤ R^2)
    (hhol : ∀ z : ℂ, z.re ∈ uIcc (T/2) (5*T/2) → |z.im| ≤ H → DifferentiableAt ℂ A z)
    (hbd : ∀ z : ℂ, z.re ∈ uIcc (T/2) (5*T/2) → |z.im| ≤ H → ‖A z‖ ≤ M) :
    ‖∫ x in T/2..5*T/2,
        A (point x 0) * window u H (Real.log ((q : ℝ)/r)) (point x 0)‖ ≤
      M * Real.exp (1-H/(2*R)) * (H*Real.pi) +
      2 * (M * Real.exp (1-((T/2)/H)^2)) * H := by
  have ha : T/2 ≤ |T/2-u| := by
    rw [abs_of_nonpos (by linarith [hu.1] : T/2-u ≤ 0)]
    linarith [hu.1]
  have hb : T/2 ≤ |5*T/2-u| := by
    rw [abs_of_nonneg (by linarith [hu.2] : 0 ≤ 5*T/2-u)]
    linarith [hu.2]
  refine (gaussian_rectangle (ν := Real.log ((q : ℝ)/r)) A (by linarith) hH hM
    (half_pos hT).le ha hb hhol hbd).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hH.le Real.pi_pos.le)
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  have hg := mul_le_mul_of_nonneg_left (integer_frequency_gap hq hr hne hR hprod) hH.le
  rw [← mul_one_div H (2*R)] <;> linarith only [hg]

def gammaPairRatio (p q v : ℂ) : ℂ :=
  (Complex.Gamma (p+v) * Complex.Gamma (q+v)) / (Complex.Gamma p * Complex.Gamma q)

theorem group_dual (p q δ w : ℂ)
    (hmid : Complex.Gamma (p+δ) * Complex.Gamma (q+δ) ≠ 0) :
    gammaPairRatio p q δ * gammaPairRatio (p+δ) (q+δ) w =
      gammaPairRatio p q (δ+w) := by
  have cancel (A B C : ℂ) (hB : B ≠ 0) : B/A * (C/B) = C/A := by
    calc
      _ = (B/B) * (C/A) := by ring
      _ = _ := by rw [div_self hB, one_mul]
  unfold gammaPairRatio
  rw [← add_assoc p δ w, ← add_assoc q δ w]
  exact cancel _ _ _ hmid

private theorem gamma_regular {s : ℂ} (h : s.im ≠ 0) :
    DifferentiableAt ℂ Complex.Gamma s ∧ Complex.Gamma s ≠ 0 := by
  have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n he
    exact h (by simpa using congrArg Complex.im he)
  constructor
  · first | exact Complex.differentiableAt_Gamma s hn | exact Complex.differentiableAt_Gamma hn | exact?
  · first | exact Complex.Gamma_ne_zero s hn | exact Complex.Gamma_ne_zero hn | exact?

end
end GaussianHeight

namespace ShiftedZetaBox

open Complex MeasureTheory GaussianHeight Filter Topology

noncomputable section

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

def B (a b w : ℂ) : ℂ := Complex.exp (w ^ 2) * X (a + w) * X (b + w)

private theorem X_reflect (s : ℂ) : X (1 - s) = X s := by
  unfold X
  rw [completedRiemannZeta₀_one_sub]
  ring

private theorem B_neg (a b w : ℂ) : B a b (-w) = B (1-a) (1-b) w := by
  simp only [B, show (-w)^2 = w^2 by ring,
    show 1-a+w = 1-(a + -w) by ring, show 1-b+w = 1-(b + -w) by ring, X_reflect]

private theorem B_diff (a b : ℂ) : Differentiable ℂ (B a b) := by
  have h : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  unfold B X
  fun_prop

private theorem divide_at_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h₀ : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ≠ 0, g z = f z / z := by
  have ha (z : ℂ) : AnalyticAt ℂ f z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hf)
  have hlocal : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f z = z * H z := by
    by_cases ht : analyticOrderAt f 0 = ⊤
    · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
      simpa only [mul_zero] using hz
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt f 0 :=
        WithTop.ne_top_iff_exists.mp ht
      cases n with
      | zero =>
        have he : analyticOrderAt f 0 = 0 := by simpa using hn.symm
        exact False.elim ((analyticOrderAt_eq_zero.mp he).elim
          (fun h => h (ha 0)) (fun h => h h₀))
      | succ k =>
        obtain ⟨A, hA, _, hfac⟩ := (ha 0).analyticOrderAt_eq_natCast.mp hn.symm
        refine ⟨fun z => z^k * A z, (analyticAt_id.pow k).mul hA, ?_⟩
        filter_upwards [hfac] with z hz
        simpa [smul_eq_mul, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hz
  obtain ⟨H, hH, hfac⟩ := hlocal
  let g := fun z : ℂ => if z = 0 then H 0 else f z / z
  have gout {z : ℂ} (hz : z ≠ 0) : g z = f z / z := if_neg hz
  refine ⟨g, ?_, fun _ hz => gout hz⟩
  intro z
  by_cases hz : z = 0
  · subst z
    have he : H =ᶠ[𝓝 0] g := by
      filter_upwards [hfac] with x hx
      by_cases h : x = 0
      · simp [g, h]
      · rw [gout h, hx]
        field_simp [h]
    exact (hH.congr he).differentiableAt
  · have hdiv : AnalyticAt ℂ (fun x : ℂ => f x / x) z := (ha z).div analyticAt_id hz
    have hn : ∀ᶠ x in 𝓝 z, x ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)
    exact (hdiv.congr (hn.mono fun _ hx => (gout hx).symm)).differentiableAt

private theorem point_ne {s : ℝ} (hs : 0 < s) (t : ℝ) : point s t ≠ 0 := by
  intro e
  exact hs.ne' (by simpa [point] using congrArg Complex.re e)

private theorem point_ne_im {y : ℝ} (hy : y ≠ 0) (x : ℝ) : point x y ≠ 0 := by
  intro e
  exact hy (by simpa [point] using congrArg Complex.im e)

private theorem inverse_pair {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (point s t)⁻¹ + (point s (-t))⁻¹ = ((2*s/(s^2+t^2) : ℝ) : ℂ) := by
  have hp : point s t * point s (-t) = (s : ℂ)^2 + (t : ℂ)^2 := by
    calc
      _ = (s : ℂ)^2 - (t : ℂ)^2 * Complex.I^2 := by
        simp only [point, Complex.ofReal_neg]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  push_cast
  rw [← hp]
  field_simp [point_ne hs t, point_ne hs (-t)] <;> simp [point] <;> ring

private theorem den_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < s^2 + t^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg t)

private theorem continuous_kernel {s : ℝ} (hs : 0 < s) :
    Continuous (fun t : ℝ => ((2*s/(s^2+t^2) : ℝ) : ℂ)) := by
  have hd : Continuous (fun t : ℝ => s^2 + t^2) := continuous_const.add (continuous_id.pow 2)
  have hc : Continuous (fun t : ℝ => 2*s/(s^2+t^2)) :=
    continuous_const.div hd (fun t => (den_pos hs t).ne')
  exact Complex.continuous_ofReal.comp hc

private theorem poisson_segment {s : ℝ} (hs : 0 < s) (U : ℝ) :
    (∫ t in -U..U, ((2*s/(s^2+t^2) : ℝ) : ℂ)) =
      ((4 * Real.arctan (U/s) : ℝ) : ℂ) := by
  have hd (t : ℝ) : HasDerivAt (fun v : ℝ => 2 * Real.arctan (v/s))
      (2*s/(s^2+t^2)) t := by
    have hv : HasDerivAt (fun v : ℝ => v/s) (1/s) t := (hasDerivAt_id t).div_const s
    have hk : 1 + (t/s)^2 = (s^2+t^2)/s^2 := by
      field_simp [hs.ne'] <;> ring
    have hi : 1/(1 + (t/s)^2) = s^2/(s^2+t^2) := by
      rw [hk]
      simp [div_eq_mul_inv, mul_comm]
    have he : 2*s/(s^2+t^2) = 2 * (1/(1+(t/s)^2) * (1/s)) := by
      rw [hi]
      field_simp [hs.ne', (den_pos hs t).ne'] <;> ring
    rw [he]
    exact ((Real.hasDerivAt_arctan (t/s)).comp t hv).const_mul (2 : ℝ)
  have hc (t : ℝ) : HasDerivAt (fun v : ℝ => ((2 * Real.arctan (v/s) : ℝ) : ℂ))
      ((2*s/(s^2+t^2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    ((continuous_kernel hs).intervalIntegrable _ _), neg_div, Real.arctan_neg]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
private theorem subtracted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * (X a * X b) +
      Complex.I * ((∫ x in -σ..σ, (B a b (point x (-U)) - X a * X b) / point x (-U)) -
           (∫ x in -σ..σ, (B a b (point x U) - X a * X b) / point x U)) := by
  let c := X a * X b
  obtain ⟨g, hg, hgo⟩ := divide_at_zero (f := fun z => B a b z - c)
    ((B_diff a b).sub (differentiable_const c)) (by simp [B, c])
  have hgval {z : ℂ} (hz : z ≠ 0) : g z = (B a b z - c)/z := hgo z hz
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  have hedge (y : ℝ) (hy : y ≠ 0) :
      (∫ x in -σ..σ, g (point x y)) = side y :=
    intervalIntegral.integral_congr (fun x _ => hgval (point_ne_im hy x))
  let R := ∫ t in -U..U, g (point σ t)
  let L := ∫ t in -U..U, g (point (-σ) t)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    g (⟨-σ, -U⟩ : ℂ) (⟨σ, U⟩ : ℂ) hg.differentiableOn
  change (((∫ x in -σ..σ, g (point x (-U))) - (∫ x in -σ..σ, g (point x U))) +
    Complex.I • R) - Complex.I • L = 0 at he
  rw [hedge (-U) (neg_ne_zero.mpr hU.ne'), hedge U hU.ne'] at he
  simp only [smul_eq_mul] at he
  have hei : Complex.I*(R-L) = -(side (-U) - side U) := by linear_combination he
  have hrect : R-L = Complex.I*(side (-U) - side U) := by
    calc
      _ = (-Complex.I)*(Complex.I*(R-L)) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I]; simp
      _ = _ := by rw [hei]; ring
  let V := fun p q : ℂ => fun t : ℝ => B p q (point σ t) / point σ t
  let P := fun t : ℝ => 2*σ/(σ^2+t^2)
  have hneg (t : ℝ) : point (-σ) t = -point σ (-t) := by simp [point] <;> ring
  have hsplit (t : ℝ) : g (point σ t) - g (point (-σ) t) =
      (V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c := by
    rw [hgval (point_ne hσ t), hgval (z := point (-σ) t)
      (by rw [hneg]; exact neg_ne_zero.mpr (point_ne hσ (-t))), hneg, B_neg]
    dsimp only [P, V]
    rw [← inverse_pair hσ t]
    simp only [div_eq_mul_inv, inv_neg]
    ring
  have hpt (x : ℝ) : Continuous (fun t : ℝ => point x t) := by unfold point; fun_prop
  have hgi (x : ℝ) : Continuous (fun t : ℝ => g (point x t)) := hg.continuous.comp (hpt x)
  have hV (p q : ℂ) : Continuous (V p q) :=
    ((B_diff p q).continuous.comp (hpt σ)).div (hpt σ) (point_ne hσ)
  have hK : Continuous (fun t : ℝ => V (1-a) (1-b) (-t)) :=
    (hV (1-a) (1-b)).comp continuous_neg
  have hsum : Continuous (fun t : ℝ => V a b t + V (1-a) (1-b) (-t)) :=
    (hV a b).add hK
  have hP : Continuous (fun t : ℝ => (P t : ℂ)*c) :=
    (continuous_kernel hσ).mul continuous_const
  have hrev : (∫ t in -U..U, V (1-a) (1-b) (-t)) =
      ∫ t in -U..U, V (1-a) (1-b) t := by
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
  have hmain : R - L =
      ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) -
        ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * c := by
    calc
      _ = ∫ t in -U..U, (g (point σ t) - g (point (-σ) t)) :=
        (intervalIntegral.integral_sub ((hgi σ).intervalIntegrable _ _)
          ((hgi (-σ)).intervalIntegrable _ _)).symm
      _ = ∫ t in -U..U, ((V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c) :=
        intervalIntegral.integral_congr (fun t _ => hsplit t)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hsum.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
          intervalIntegral.integral_add ((hV a b).intervalIntegrable _ _) (hK.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, hrev]
        exact congrArg (fun q : ℂ =>
          ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) - q*c)
          (poisson_segment hσ U)
  exact (sub_eq_iff_eq_add.mp (hmain.symm.trans hrect)).trans (add_comm _ _)

private theorem horizontal_kernel {U : ℝ} (hU : 0 < U) (x : ℝ) :
    (point x (-U))⁻¹ - (point x U)⁻¹ = Complex.I * ((2*U/(U^2+x^2) : ℝ) : ℂ) := by
  have hp : point x (-U) * point x U = (U : ℂ)^2 + (x : ℂ)^2 := by
    calc
      _ = (x : ℂ)^2 - (U : ℂ)^2 * Complex.I^2 := by
        simp only [point, Complex.ofReal_neg]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  push_cast
  rw [← hp]
  field_simp [point_ne_im (neg_ne_zero.mpr hU.ne') x, point_ne_im hU.ne' x] <;>
    simp [point] <;> ring

/-- Finite direct-plus-dual identity. The residue coefficient is exactly `2π`;
both horizontal errors retain the Gaussian factor in `B`. -/
set_option maxHeartbeats 1600000 in
theorem finite_shifted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((2 * Real.pi : ℝ) : ℂ) * (X a * X b) +
      Complex.I * ((∫ x in -σ..σ, B a b (point x (-U)) / point x (-U)) -
                   (∫ x in -σ..σ, B a b (point x U) / point x U)) := by
  let c := X a * X b
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  let raw := fun y : ℝ => ∫ x in -σ..σ, B a b (point x y) / point x y
  let pole := fun y : ℝ => ∫ x in -σ..σ, (point x y)⁻¹
  have hpt (y : ℝ) : Continuous (fun x : ℝ => point x y) := by unfold point; fun_prop
  have hi (y : ℝ) (hy : y ≠ 0) : Continuous (fun x : ℝ => (point x y)⁻¹) :=
    (hpt y).inv₀ (point_ne_im hy)
  have hedge (y : ℝ) (hy : y ≠ 0) : side y = raw y - pole y * c := by
    have h₁ : Continuous (fun x : ℝ => B a b (point x y) / point x y) :=
      ((B_diff a b).continuous.comp (hpt y)).div (hpt y) (point_ne_im hy)
    have h₂ : Continuous (fun x : ℝ => (point x y)⁻¹ * c) := (hi y hy).mul continuous_const
    calc
      _ = ∫ x in -σ..σ, (B a b (point x y) / point x y - (point x y)⁻¹ * c) := by
        apply intervalIntegral.integral_congr
        intro x _
        change (B a b (point x y) - c) / point x y = _
        rw [sub_div, div_eq_mul_inv c, mul_comm c]
      _ = _ := by
        rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const]
  have hm := neg_ne_zero.mpr hU.ne'
  have hp : pole (-U) - pole U = Complex.I * ((4 * Real.arctan (σ/U) : ℝ) : ℂ) := by
    calc
      _ = ∫ x in -σ..σ, ((point x (-U))⁻¹ - (point x U)⁻¹) :=
        (intervalIntegral.integral_sub ((hi (-U) hm).intervalIntegrable _ _)
          ((hi U hU.ne').intervalIntegrable _ _)).symm
      _ = ∫ x in -σ..σ, Complex.I * ((2*U/(U^2+x^2) : ℝ) : ℂ) :=
        intervalIntegral.integral_congr (fun x _ => horizontal_kernel hU x)
      _ = _ := by rw [intervalIntegral.integral_const_mul, poisson_segment hU σ]
  have hp' : Complex.I * (pole (-U) - pole U) = -((4 * Real.arctan (σ/U) : ℝ) : ℂ) := by
    rw [hp, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hangle : Real.arctan ((U/σ)⁻¹) = Real.pi/2 - Real.arctan (U/σ) := by
    first | exact Real.arctan_inv_of_pos (div_pos hU hσ) | exact?
  rw [show (U/σ)⁻¹ = σ/U by simp [div_eq_mul_inv, mul_comm]] at hangle
  have hcoef : ((4 * Real.arctan (U/σ) : ℝ) : ℂ) + ((4 * Real.arctan (σ/U) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by linarith only [hangle])
  calc
    _ = ((4 * Real.arctan (U/σ) : ℝ) : ℂ)*c + Complex.I*(side (-U) - side U) :=
      subtracted_identity a b hσ hU
    _ = ((4 * Real.arctan (U/σ) : ℝ) : ℂ)*c + Complex.I*(raw (-U) - raw U) -
        (Complex.I*(pole (-U) - pole U))*c := by
      rw [hedge (-U) hm, hedge U hU.ne']
      ring
    _ = _ := by
      change _ = ((2 * Real.pi : ℝ) : ℂ)*c + Complex.I*(raw (-U) - raw U)
      rw [hp', ← hcoef]
      ring

end
end ShiftedZetaBox



end Problem
