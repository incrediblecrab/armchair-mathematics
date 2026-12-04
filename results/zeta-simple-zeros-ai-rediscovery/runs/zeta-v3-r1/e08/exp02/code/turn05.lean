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
def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def mass (H : ℕ) : ℝ := ∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)
def kernel (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem kernel_dvd (n : ℕ) : kernel n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem kernel_squarefree (n : ℕ) : Squarefree (kernel n) :=
  Nat.squarefree_prod_primeFactors n

theorem mu_sq_of_squarefree {d : ℕ} (hd : Squarefree d) : mu d ^ 2 = 1 := by
  unfold mu
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd]
  push_cast
  rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
  norm_num

private theorem prime_times_totient {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) :
    (p*a).totient = p*a.totient := by
  first
  | exact Nat.totient_mul_of_prime_of_dvd hp ha
  | simpa only [mul_comm] using Nat.totient_mul_of_prime_of_dvd hp ha
  | exact Nat.totient_mul_of_prime_of_dvd ha hp
  | exact?
  | have extract (n : ℕ) (hn : n ≠ 0) :
        ∃ e r : ℕ, n = p^e * r ∧ ¬ p ∣ r := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases h : p ∣ n
        · obtain ⟨b, rfl⟩ := h
          have hb : b ≠ 0 := by rintro rfl; simp at hn
          have hlt : b < p*b := by
            simpa only [one_mul] using
              (mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hb))
          obtain ⟨e, r, he, hr⟩ := ih b hlt hb
          exact ⟨e+1, r, by rw [he, pow_succ]; ring, hr⟩
        · exact ⟨0, n, by simp, h⟩
    obtain ⟨b, rfl⟩ := ha
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨e, r, he, hr⟩ := extract b hb
    have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr hr
    have hmul (j : ℕ) : (p^j*r).totient = (p^j).totient*r.totient := by
      apply Nat.totient_mul
      first | exact hc.pow_left j | exact?
    have hpow (j : ℕ) : (p^(j+1)).totient = p^j*(p-1) := by
      first
      | exact Nat.totient_prime_pow_succ hp j
      | simpa only [mul_comm] using Nat.totient_prime_pow_succ hp j
      | exact?
    have he' : p*b = p^(e+1)*r := by rw [he, pow_succ]; ring
    rw [he', show p*(p^(e+1)*r) = p^(e+1+1)*r by rw [pow_succ p (e+1)]; ring,
      hmul (e+1+1), hmul (e+1), hpow (e+1), hpow e, pow_succ p e]
    ring

theorem totient_absorb (d m : ℕ) (hm : m ≠ 0)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d) :
    (d*m).totient = d.totient*m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk0 : k ≠ 0 := by rintro rfl; simp at hm
    have hklt : k < p*k := by
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk0))
    have hdk := ih k hklt hk0 (fun q hq hqk => hall q hq (dvd_mul_of_dvd_right hqk p))
    have hpd : p ∣ d := hall p hp ⟨k, rfl⟩
    have hpt : p ∣ d*k := hpd.trans ⟨k, rfl⟩
    rw [show d*(p*k) = p*(d*k) by ring, prime_times_totient hp hpt, hdk]
    ring

theorem prime_support_prod {p d : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ n ∈ s, p ∣ n → p ∣ d) (h : p ∣ ∏ n ∈ s, n) : p ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at h
  | @insert n s hn ih =>
    rw [Finset.prod_insert hn] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact hs n (Finset.mem_insert_self ..) h
    · exact ih (fun a ha => hs a (Finset.mem_insert_of_mem ha)) h

theorem fiber_bound (d : ℕ) (hd : 0 < d) (s : Finset ℕ)
    (hpos : ∀ n ∈ s, 0 < n) (hdvd : ∀ n ∈ s, d ∣ n)
    (hsupp : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ d) :
    ∑ n ∈ s, 1 / (n : ℝ) ≤ 1 / (d.totient : ℝ) := by
  let M := ∏ n ∈ s, n
  let t := fun n => d*(M/n)
  have hM : 0 < M := Finset.prod_pos hpos
  have hdiv (n : ℕ) (hn : n ∈ s) : n ∣ M := Finset.dvd_prod_of_mem id hn
  have hcan (n : ℕ) (hn : n ∈ s) : M/n*n = M := Nat.div_mul_cancel (hdiv n hn)
  have htmem (n : ℕ) (hn : n ∈ s) : t n ∈ M.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hM.ne'⟩
    obtain ⟨a, ha⟩ := hdvd n hn
    refine ⟨a, ?_⟩
    calc
      M = M/n*n := (hcan n hn).symm
      _ = d*(M/n)*a := by rw [ha]; ring
  have hq (n : ℕ) (hn : n ∈ s) : 0 < M/n :=
    Nat.div_pos (Nat.le_of_dvd hM (hdiv n hn)) (hpos n hn)
  have hinj : Set.InjOn t (↑s : Set ℕ) := by
    intro a ha b hb hab
    have he : M/a = M/b := Nat.eq_of_mul_eq_mul_left hd hab
    have hb' := hcan b hb
    rw [← he] at hb'
    exact Nat.eq_of_mul_eq_mul_left (hq a ha) ((hcan a ha).trans hb'.symm)
  have ht (n : ℕ) (hn : n ∈ s) : (t n).totient = d.totient*(M/n) := by
    apply totient_absorb d (M/n) (hq n hn).ne'
    intro p hp hpn
    apply prime_support_prod hp s (fun a ha => hsupp a ha p hp)
    exact hpn.trans (by
      show M/n ∣ M
      exact ⟨n, (hcan n hn).symm⟩)
  have hsum : ∑ n ∈ s, (t n).totient ≤ M := calc
    _ = ∑ j ∈ s.image t, j.totient := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ M.divisors, j.totient := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj; exact htmem n hn)
      (by intros; omega)
    _ = _ := Nat.sum_totient M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  calc
    _ = (∑ n ∈ s, ((t n).totient : ℝ)) / ((M : ℝ)*d.totient) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos n hn
      have hf : ((M/n : ℕ) : ℝ)*n = M := by exact_mod_cast hcan n hn
      apply (div_eq_div_iff hn'.ne' (mul_pos hMr hφ).ne').mpr
      rw [ht n hn, Nat.cast_mul, ← hf]
      ring
    _ ≤ (M : ℝ) / ((M : ℝ)*d.totient) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hMr hφ).le
      exact_mod_cast hsum
    _ = _ := by field_simp [hMr.ne', hφ.ne']

theorem harmonic_le_mass (H : ℕ) :
    ∑ n ∈ indices H, 1 / (n : ℝ) ≤ mass H := by
  have hki (n : ℕ) (hn : n ∈ indices H) : kernel n ∈ indices H := by
    have hb := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos (kernel_dvd n) hb.1, (Nat.le_of_dvd hb.1 (kernel_dvd n)).trans hb.2⟩
  calc
    _ = ∑ n ∈ indices H, ∑ d ∈ indices H,
        (if kernel n = d then 1 / (n : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hki n hn]
    _ = ∑ d ∈ indices H, ∑ n ∈ indices H,
        (if kernel n = d then 1 / (n : ℝ) else 0) := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← Finset.sum_filter]
      let s := (indices H).filter (fun n => kernel n = d)
      change ∑ n ∈ s, 1 / (n : ℝ) ≤ mu d ^ 2 / (d.totient : ℝ)
      have hs (n : ℕ) (hn : n ∈ s) := Finset.mem_filter.mp hn
      have hnpos (n : ℕ) (hn : n ∈ s) : 0 < n := (Finset.mem_Icc.mp (hs n hn).1).1
      by_cases he : s.Nonempty
      · obtain ⟨a, ha⟩ := he
        have hsq := kernel_squarefree a
        rw [(hs a ha).2] at hsq
        rw [mu_sq_of_squarefree hsq]
        apply fiber_bound d (Finset.mem_Icc.mp hd).1 s hnpos
        · intro n hn
          rw [← (hs n hn).2]
          exact kernel_dvd n
        · intro n hn p hp hpn
          rw [← (hs n hn).2]
          apply Finset.dvd_prod_of_mem id
          exact Nat.mem_primeFactors.mpr ⟨hp, hpn, (hnpos n hn).ne'⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
        positivity

theorem log_le_harmonic (H : ℕ) :
    Real.log ((H : ℝ) + 1) ≤ ∑ n ∈ indices H, 1 / (n : ℝ) := by
  induction H with
  | zero =>
    have he : indices 0 = ∅ := by
      ext n
      simp [indices]
    simp [he]
  | succ H ih =>
    have hi : indices (H+1) = insert (H+1) (indices H) := by
      ext n
      simp only [indices, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : H+1 ∉ indices H := by simp [indices]
    rw [hi, Finset.sum_insert hn]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    let x := (H : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by linarith
    have hstep : Real.log (x+1) - Real.log x ≤ 1/x := calc
      _ = Real.log ((x+1)/x) := (Real.log_div hx'.ne' hx.ne').symm
      _ ≤ (x+1)/x - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hx)
      _ = _ := by field_simp [hx.ne'] <;> ring
    change Real.log x ≤ _ at ih
    change Real.log (x+1) ≤ 1/x + _
    linarith

theorem inverse_mass_le_inverse_log {H : ℕ} (hH : 1 ≤ H) :
    1 / mass H ≤ 1 / Real.log ((H : ℝ) + 1) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact one_div_le_one_div_of_le (Real.log_pos (by linarith))
    ((log_le_harmonic H).trans (harmonic_le_mass H))

end
end MollifierDiagonal



end Problem
