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

namespace MollifierDiagonal

noncomputable section

def indices (H : ℕ) := Finset.Icc 1 H

def multipleSum (H : ℕ) (x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ h ∈ indices H, if d ∣ h then x h else 0

def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

def mass (H : ℕ) : ℝ := ∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)

def opt (H d : ℕ) : ℝ := mu d / (d.totient : ℝ) / mass H

theorem filter_divisors {H n : ℕ} (hn : n ∈ indices H) :
    (indices H).filter (fun d => d ∣ n) = n.divisors := by
  obtain ⟨hn1, hnH⟩ := Finset.mem_Icc.mp hn
  ext d
  simp only [Finset.mem_filter, indices, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnH⟩, hd⟩

theorem transpose_sum (H : ℕ) (w x : ℕ → ℝ) :
    ∑ d ∈ indices H, w d * multipleSum H x d =
      ∑ h ∈ indices H, x h * ∑ d ∈ h.divisors, w d := by
  simp only [multipleSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← filter_divisors hh, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ h <;> simp [hd, mul_comm]

theorem gcd_kernel {H h k : ℕ} (hh : h ∈ indices H) :
    ∑ d ∈ indices H, (if d ∣ h ∧ d ∣ k then (d.totient : ℝ) else 0) =
      (h.gcd k : ℝ) := by
  have hh1 := (Finset.mem_Icc.mp hh).1
  have hg : h.gcd k ∈ indices H := Finset.mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left _ hh1, (Nat.gcd_le_left _ hh1).trans (Finset.mem_Icc.mp hh).2⟩
  simp_rw [← Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, filter_divisors hg]
  exact_mod_cast Nat.sum_totient (h.gcd k)

theorem diagonal_factorization (H : ℕ) (x : ℕ → ℝ) :
    ∑ d ∈ indices H, (d.totient : ℝ) * (multipleSum H x d)^2 =
      ∑ h ∈ indices H, ∑ k ∈ indices H, (h.gcd k : ℝ) * x h * x k := by
  calc
    _ = ∑ d ∈ indices H, ∑ h ∈ indices H, ∑ k ∈ indices H,
          (if d ∣ h ∧ d ∣ k then (d.totient : ℝ) else 0) * x h * x k := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pow_two, multipleSum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hh : d ∣ h <;> by_cases hk : d ∣ k <;> simp [hh, hk, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, gcd_kernel hh]

theorem mu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have hs (f : ArithmeticFunction ℤ) :
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        ∑ d ∈ n.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  have hm : ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have hc : ∑ d ∈ n.divisors, mu d =
      ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by simp [mu]
  rw [hc, ← hs, hm]
  by_cases hn : n = 1 <;> simp [hn]

theorem constraint {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) :
    ∑ d ∈ indices H, mu d * multipleSum H x d = x 1 := by
  rw [transpose_sum]
  simp [mu_divisors, mul_ite, indices, hH]

theorem indices_succ (H : ℕ) : indices (H+1) = insert (H+1) (indices H) := by
  ext i
  simp only [indices, Finset.mem_Icc, Finset.mem_insert]
  omega

theorem multipleSum_succ (H : ℕ) (x : ℕ → ℝ) (d : ℕ) :
    multipleSum (H+1) x d =
      (if d ∣ H+1 then x (H+1) else 0) + multipleSum H x d := by
  have hn : H+1 ∉ indices H := by simp [indices]
  simp [multipleSum, indices_succ, hn]

theorem multipleSum_onto (H : ℕ) (y : ℕ → ℝ) :
    ∃ x : ℕ → ℝ, ∀ d ∈ indices H, multipleSum H x d = y d := by
  induction H generalizing y with
  | zero =>
    refine ⟨fun _ => 0, fun d hd => ?_⟩
    have := Finset.mem_Icc.mp hd
    omega
  | succ H ih =>
    let z := fun d : ℕ => y d - if d ∣ H+1 then y (H+1) else 0
    obtain ⟨x, hx⟩ := ih z
    let x' := fun h : ℕ => if h = H+1 then y (H+1) else x h
    have hsame (d : ℕ) : multipleSum H x' d = multipleSum H x d := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hle := (Finset.mem_Icc.mp hh).2
      have hne : h ≠ H+1 := by omega
      simp [x', hne]
    refine ⟨x', fun d hd => ?_⟩
    rw [multipleSum_succ, hsame, show x' (H+1) = y (H+1) from if_pos rfl]
    rw [indices_succ, Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · have hz : multipleSum H x (H+1) = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        have hb := Finset.mem_Icc.mp hh
        exact if_neg (by intro hdiv; have := Nat.le_of_dvd hb.1 hdiv; omega)
      simp [hz]
    · rw [hx d hd]
      dsimp only [z]
      ring

theorem mass_pos {H : ℕ} (hH : 1 ≤ H) : 0 < mass H := by
  have h1 : 1 ∈ indices H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  have hp : (0 : ℝ) < mu 1 ^ 2 / (Nat.totient 1 : ℝ) := by norm_num [mu]
  exact hp.trans_le (Finset.single_le_sum (f := fun d : ℕ => mu d ^ 2 / (d.totient : ℝ))
    (fun d _ => by positivity) h1)

theorem opt_normalized {H : ℕ} (hH : 1 ≤ H) :
    ∑ d ∈ indices H, mu d * opt H d = 1 := by
  calc
    _ = (∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)) / mass H := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [opt, div_eq_mul_inv]
      ring
    _ = 1 := div_self (mass_pos hH).ne'

theorem opt_pair {H : ℕ} (hH : 1 ≤ H) (y : ℕ → ℝ) :
    ∑ d ∈ indices H, (d.totient : ℝ) * y d * opt H d =
      (∑ d ∈ indices H, mu d * y d) / mass H := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hφ := Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
  have hφ' : (d.totient : ℝ) ≠ 0 := by exact_mod_cast hφ.ne'
  unfold opt
  field_simp [hφ', (mass_pos hH).ne']

def quadratic (H : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ h ∈ indices H, ∑ k ∈ indices H, (h.gcd k : ℝ) * x h * x k

theorem exact_gap {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) (hx : x 1 = 1) :
    quadratic H x - 1 / mass H =
      ∑ d ∈ indices H, (d.totient : ℝ) * (multipleSum H x d - opt H d)^2 := by
  let y := multipleSum H x
  have hxy := opt_pair hH y
  have hoo := opt_pair hH (opt H)
  rw [opt_normalized hH] at hoo
  have hy : ∑ d ∈ indices H, mu d * y d = 1 := (constraint hH x).trans hx
  rw [hy] at hxy
  unfold quadratic
  rw [← diagonal_factorization]
  change (∑ d ∈ indices H, (d.totient : ℝ) * (y d)^2) - 1 / mass H = _
  calc
    _ = (∑ d ∈ indices H, (d.totient : ℝ) * (y d)^2) -
          2 * (∑ d ∈ indices H, (d.totient : ℝ) * y d * opt H d) +
          ∑ d ∈ indices H, (d.totient : ℝ) * opt H d * opt H d := by rw [hxy, hoo]; ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [y]
      ring

theorem minimum {H : ℕ} (hH : 1 ≤ H) :
    (∀ x : ℕ → ℝ, x 1 = 1 → 1 / mass H ≤ quadratic H x) ∧
    (∃ x : ℕ → ℝ, x 1 = 1 ∧ quadratic H x = 1 / mass H) := by
  constructor
  · intro x hx
    apply sub_nonneg.mp
    rw [exact_gap hH x hx]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · obtain ⟨x, hx⟩ := multipleSum_onto H (opt H)
    have h1 : x 1 = 1 := by
      rw [← constraint hH x, ← opt_normalized hH]
      exact Finset.sum_congr rfl fun d hd => by rw [hx d hd]
    refine ⟨x, h1, sub_eq_zero.mp ?_⟩
    rw [exact_gap hH x h1]
    exact Finset.sum_eq_zero fun d hd => by simp [hx d hd]

def diagonal (H : ℕ) (b : ℕ → ℝ) : ℝ := quadratic H (fun h => b h / h)

theorem diagonal_minimum {H : ℕ} (hH : 1 ≤ H) :
    (∀ b : ℕ → ℝ, b 1 = 1 → 1 / mass H ≤ diagonal H b) ∧
    (∃ b : ℕ → ℝ, b 1 = 1 ∧ diagonal H b = 1 / mass H) := by
  obtain ⟨lower, attain⟩ := minimum hH
  constructor
  · intro b hb
    exact lower (fun h => b h / h) (by simp [hb])
  · obtain ⟨x, hx, hQ⟩ := attain
    refine ⟨fun h => (h : ℝ) * x h, by simp [hx], ?_⟩
    calc
      _ = quadratic H x := by
        unfold diagonal quadratic
        refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => ?_
        have hhp : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
        have hkp : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        field_simp [hhp.ne', hkp.ne']
      _ = _ := hQ

end
end MollifierDiagonal



end Problem
